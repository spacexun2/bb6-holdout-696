"""Check public artifact paths, paper inputs, ASCII TeX and the Lean manifest."""

import argparse
import gzip
import hashlib
from pathlib import Path
import re
import sys
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parent
TEXT = {".bbl", ".bib", ".bits", ".cpp", ".inc", ".js", ".json", ".lean", ".log",
        ".md", ".py", ".sha256", ".tex", ".tsv", ".txt", ""}
HOST = re.compile("|".join((
    r"[A-Za-z]:[/\\]Users[/\\]",
    r"(?<![\w])[DE]:[/\\]",
    "Codex-" + "(?:Workspaces|Caches)",
    r"(?i:\b" + "ad" + r"min\b)",
)), re.I)
EMAIL = re.compile(r"(?<![\w.+-])[\w.+-]{1,64}@[\w.-]{1,253}\.[A-Za-z]{2,}")
HAN = re.compile(r"[\u3400-\u4dbf\u4e00-\u9fff\uf900-\ufaff\U00020000-\U000323af]")
MD_LINK = re.compile(r"(?<!\w)!?\[[^]\n]+\]\((<[^>\n]+>|[^\s)]+)\)")
MD_REFERENCE = re.compile(r"(?m)^\s*\[[^\]\n]+\]:\s*(<[^>\n]+>|[^\s)]+)")
TEX_INPUT = re.compile(r"\\(input|include|bibliography)\{([^}]+)\}")
DETOKENIZE = re.compile(r"\\detokenize\{([^}]+)\}")


def public_text(label, content, errors):
    for category, pattern in (("host path or account", HOST), ("email", EMAIL), ("Han character", HAN)):
        match = pattern.search(content)
        if match:
            line = content.count("\n", 0, match.start()) + 1
            errors.append(f"{label}:{line}: {category}: {match[0]!r}")


def markdown_body(source):
    source = re.sub(r"(?ms)^[ \t]*(?:```|~~~)[^\n]*\n.*?^[ \t]*(?:```|~~~)[ \t]*$", "", source)
    return re.sub(r"`[^`\n]+`", "", source)


def heading_slugs(source):
    previous = {}
    for name in re.findall(r"(?m)^#{1,6}\s+(.+?)\s*#*\s*$", source):
        name = re.sub(r"<[^>]+>", "", name)
        slug = re.sub(r"[^\w\- ]", "", name.lower()).replace(" ", "-")
        index = previous.get(slug, 0)
        previous[slug] = index + 1
        yield slug if index == 0 else f"{slug}-{index}"
    yield from re.findall(r"""<a\s+(?:id|name)=["']([^"']+)["']""", source)


def relative_link(file, target, errors, headings):
    try:
        parts = urlsplit(target.strip("<>"))
    except ValueError:
        errors.append(f"{file.relative_to(ROOT)}: malformed link {target}")
        return 1
    if parts.scheme or parts.netloc:
        return 0
    path = ((file.parent / unquote(parts.path)) if parts.path else file).resolve()
    if not path.is_relative_to(ROOT) or not path.exists():
        errors.append(f"{file.relative_to(ROOT)}: unresolved relative link {target}")
    elif parts.fragment and path.suffix.lower() == ".md":
        if path not in headings:
            headings[path] = set(heading_slugs(markdown_body(path.read_text(encoding="utf-8"))))
        if unquote(parts.fragment) not in headings[path]:
            errors.append(f"{file.relative_to(ROOT)}: missing heading in {target}")
    return 1


def payload_files():
    for entry in ROOT.iterdir():
        if entry.name == ".git":
            continue
        if entry.is_dir():
            yield from (file for file in entry.rglob("*") if file.is_file())
        elif entry.is_file():
            yield entry


def manifest(errors):
    table = ROOT / "paper" / "app-artifacts.tex"
    expected = {}
    for line in table.read_text(encoding="ascii").splitlines():
        if ".lean}" not in line:
            continue
        fields = DETOKENIZE.findall(line)
        if len(fields) < 3 or any(not re.fullmatch(r"[0-9a-f]{32}", s) for s in fields[-2:]):
            errors.append(f"Unrecognized Lean manifest row: {line}")
            continue
        name = "/".join(fields[:-2])
        if name in expected:
            errors.append(f"Duplicate manifest path: {name}")
        expected[name] = "".join(fields[-2:])
    note_sources = ROOT / "notes" / "lean"
    ancestry_sources = ROOT / "ancestry-note" / "lean"
    actual = {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
              for p in payload_files() if p.suffix == ".lean"
              and not p.is_relative_to(note_sources) and not p.is_relative_to(ancestry_sources)}
    if len(expected) != 93 or len(actual) != 93:
        errors.append(f"Expected 93 Lean files, appendix has {len(expected)}, disk has {len(actual)}")
    for name in sorted(set(expected) | set(actual)):
        if expected.get(name) != actual.get(name):
            errors.append(f"Lean SHA-256 mismatch or missing manifest entry: {name}")
    return len(actual)


def note_manifest(errors):
    table = ROOT / "notes" / "lean.sha256"
    folder = table.parent / "lean"
    if not table.is_file():
        errors.append("Missing supplemental Lean manifest: notes/lean.sha256")
        return 0
    expected = {}
    for line in table.read_text(encoding="ascii").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (lean/[\w./-]+\.lean)", line)
        if not match or match[2] in expected:
            errors.append(f"Invalid supplemental Lean manifest row: {line}")
            continue
        expected[match[2]] = match[1]
    actual = {p.relative_to(table.parent).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
              for p in folder.rglob("*.lean")}
    if not expected:
        errors.append("The supplemental Lean manifest is empty.")
    for name in sorted(set(expected) | set(actual)):
        if expected.get(name) != actual.get(name):
            errors.append(f"Supplemental Lean SHA-256 mismatch or missing path: {name}")
    return len(actual)


def ancestry_manifest(errors):
    folder = ROOT / "ancestry-note"
    manifest_path = folder / "SHA256SUMS"
    expected = {}
    for line in manifest_path.read_text(encoding="ascii").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  ([\w./-]+)", line)
        if not match or ".." in Path(match[2]).parts or match[2] in expected:
            errors.append(f"Invalid ancestry manifest entry: {line}")
            continue
        expected[match[2]] = match[1]
    actual = {p.relative_to(folder).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
              for p in folder.rglob("*") if p.is_file() and p != manifest_path}
    if not expected:
        errors.append("The ancestry asset manifest is empty.")
    for name in sorted(expected.keys() | actual.keys()):
        if expected.get(name) != actual.get(name):
            errors.append(f"Ancestry SHA-256 mismatch or missing path: {name}")
    return len(actual)


def scan(errors, require_pdf):
    text_count = link_count = 0
    headings = {}
    pdf = []
    for file in sorted(payload_files()):
        label = file.relative_to(ROOT).as_posix()
        public_text("filename", label, errors)
        if file.suffix == ".pdf":
            pdf.append(file)
            continue
        if file.suffix == ".gz":
            if file.with_suffix("").suffix == ".bin":
                # The generator stores fixed-width numeric records in binary.
                continue
            content = gzip.decompress(file.read_bytes())
        elif file.suffix in TEXT:
            content = file.read_bytes()
        else:
            errors.append(f"Unrecognized release file type: {label}")
            continue
        try:
            body = content.decode("ascii" if file.suffix in {".bbl", ".bib", ".tex"} else "utf-8")
        except UnicodeDecodeError as error:
            errors.append(f"{label}: {error}")
            continue
        text_count += 1
        public_text(label, body, errors)
        if file.suffix == ".md":
            prose = markdown_body(body)
            for target in (*MD_LINK.findall(prose), *MD_REFERENCE.findall(prose)):
                link_count += relative_link(file, target, errors, headings)
        if file.suffix == ".tex":
            for command, names in TEX_INPUT.findall(body):
                for name in names.split(","):
                    suffix = ".bib" if command == "bibliography" else ".tex"
                    target = name if Path(name).suffix else name + suffix
                    link_count += relative_link(file, target, errors, headings)
    pdf_pages = 0
    try:
        import pymupdf
    except ImportError:
        try:
            from pypdf import PdfReader
        except ImportError:
            if require_pdf:
                errors.append("Install PyMuPDF or pypdf to use --pdf.")
        else:
            for file in pdf:
                label = file.relative_to(ROOT).as_posix()
                document = PdfReader(file)
                pdf_pages += len(document.pages)
                public_text(f"{label} metadata", str(document.metadata), errors)
                for number, page in enumerate(document.pages, 1):
                    public_text(f"{label} page {number}", page.extract_text(), errors)
    else:
        for file in pdf:
            label = file.relative_to(ROOT).as_posix()
            with pymupdf.open(file) as document:
                pdf_pages += len(document)
                public_text(f"{label} metadata", str(document.metadata), errors)
                for page in document:
                    public_text(f"{label} page {page.number + 1}", page.get_text(), errors)
    root_pdf = ROOT / "bb6-holdout-696.pdf"
    built_pdf = ROOT / "paper" / "build" / "main.pdf"
    note_pdf = ROOT / "bb6-holdout-research-note.pdf"
    restart_pdf = ROOT / "restart-note" / "note.pdf"
    gap_pdf = ROOT / "gap-iteration-note" / "note.pdf"
    ancestry_pdf = ROOT / "ancestry-note" / "main.pdf"
    consolidated_pdf = ROOT / "consolidated-note" / "main.pdf"
    if set(pdf) != {root_pdf, built_pdf, note_pdf, restart_pdf, gap_pdf, ancestry_pdf, consolidated_pdf}:
        errors.append("Expected the two main-paper copies, the four note PDFs and consolidated paper.")
    elif root_pdf.read_bytes() != built_pdf.read_bytes():
        errors.append("The repository-root PDF differs from the built paper.")
    return text_count, link_count, pdf_pages


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pdf", action="store_true", help="require PDF text checks (PyMuPDF or pypdf)")
    args = parser.parse_args()
    errors = []
    lean_files = manifest(errors)
    note_files = note_manifest(errors)
    ancestry_files = ancestry_manifest(errors)
    texts, links, pages = scan(errors, args.pdf)
    if errors:
        print("\n".join(errors), file=sys.stderr)
        print(f"Release verification failed: {len(errors)} errors.", file=sys.stderr)
        return 1
    print(f"Lean hashes: {lean_files}/{lean_files} match paper/app-artifacts.tex.")
    print(f"Supplemental Lean hashes: {note_files}/{note_files} match notes/lean.sha256.")
    print(f"Ancestry assets: {ancestry_files}/{ancestry_files} match ancestry-note/SHA256SUMS.")
    print(f"Relative links: {links} resolved.")
    print(f"Forbidden text: 0 matches across {texts} files.")
    print("Main paper PDF copies: byte-identical.")
    if pages:
        print(f"PDF: {pages} pages checked, 0 forbidden matches.")
    else:
        print("PDF text scan skipped (PyMuPDF and pypdf unavailable); use --pdf to require it.")
    print("Release verification passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
