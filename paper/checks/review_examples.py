"""Short reproducible audit of snapshot data and three ordinary singleton writes."""

from argparse import ArgumentParser
import gzip
from hashlib import sha256
from pathlib import Path
import re
import sys

ROOT=Path(__file__).resolve().parents[2]
BASE=ROOT/"696-campaign-2026-11-28T0015"
sys.path.insert(0,str(BASE))
from check_trip import raw,transduce

DATABASE_GZIP_SHA256 = {
    "81c43b57e7fe618b5b42a961d0b02837caebb73fd80df7e68089c78c9d81aa1f",
    "6fe9b83d5d9eb0c26c67e9a660b58592c4f94c782f5a662ab3bf2c69f4e05712",
}
DATABASE_TEXT_SHA256 = "23cf7435802d157b685840bba96a9d1ad4e11b2607587af9b40ec62fc6758b68"


def check_sources(frozen, database):
    rules=(ROOT/"696-focus-2026-11-27T2353"/"RightCycle.lean").read_text(encoding="utf-8")
    rules=rules.split("def rule",1)[1].split("structure Config",1)[0]
    parsed={}
    for state,read,action in re.findall(r"\| \.([a-f]), (true|false)\s+=> ([^\n]+)",rules):
        if action=="none":
            parsed[state,read]="---"
        else:
            write,direction,target=re.fullmatch(r"some ⟨(true|false), \.(left|right), \.([a-f])⟩",action).groups()
            parsed[state,read]=f"{int(write=='true')}{direction[0].upper()}{target.upper()}"
    lean_machine="_".join(parsed[q,"false"]+parsed[q,"true"] for q in "abcdef")
    machine_rows = (("sec-intro.tex", 696), ("sec-obstructions.tex", 58953),
                    ("sec-obstructions.tex", 55875), ("sec-obstructions.tex", 36869))
    if frozen is not None and frozen.is_file():
        assert sha256(frozen.read_bytes()).hexdigest() == (
            "a5229ff6abd03dd30c59784c0d4e1465754991d197878c139951860ddcab556a")
        holdouts = frozen.read_text(encoding="ascii").splitlines()
        assert len(holdouts) == 608 and holdouts[1].startswith("696 ")
        by_id = dict(line.split() for line in holdouts)
        assert lean_machine == by_id["696"]
        for name, number in machine_rows:
            tex = (ROOT / "paper" / name).read_text(encoding="ascii")
            assert by_id[str(number)].replace("_", "\\_") in tex
        print("Frozen holdout SHA-256, 608 entries and cited machine strings verified.")
    else:
        print("Skipped frozen holdout checks: supply --holdouts PATH from the release README.")
    if database is not None and database.is_file():
        archive = database.read_bytes()
        archive_hash = sha256(archive).hexdigest()
        if archive_hash not in DATABASE_GZIP_SHA256:
            raise SystemExit(f"Unexpected database gzip SHA-256: {archive_hash}. See the release README.")
        payload = gzip.decompress(archive)
        if sha256(payload).hexdigest() != DATABASE_TEXT_SHA256:
            raise SystemExit("Unexpected decompressed database SHA-256.")
        original = payload.decode("ascii").splitlines()
        assert len(original) == 181851
        assert lean_machine in original[696].split()
        for name, number in machine_rows:
            tex = (ROOT / "paper" / name).read_text(encoding="ascii")
            assert original[number].split()[0].replace("_", "\\_") in tex
        print("Database gzip and decompressed SHA-256, 181,851 entries and cited zero-based indices verified.")
    else:
        print("Skipped database checks: supply --database PATH from the release README.")
    manuscript_table=(ROOT/"paper"/"sec-machine.tex").read_text(encoding="utf-8")
    for line, read in (("read 0","false"),("read 1","true")):
        table_row=next(row for row in manuscript_table.splitlines() if row.startswith(line))
        cells=[re.search(r"[01][RL][A-F]|---",cell).group(0) for cell in table_row.split("&")[1:]]
        assert cells==[parsed[q,read] for q in "abcdef"]
    right=(ROOT/"paper"/"sec-right.tex").read_text(encoding="utf-8")
    block=right.split("groups of ten:",1)[1].split("\\end{center}",1)[0]
    word="".join(part.replace(" ","") for part in re.findall(r"\\texttt\{([01 ]+)\}",block))
    assert len(word)==119
    assert f"0x{int(word,2):x}" in right
    proof_data=(BASE/"wide"/"WideData.lean").read_text(encoding="utf-8")
    assert re.search(r'\.leaf ⟨"([01]{119})"',proof_data).group(1)==word
    print("The Lean transition table and 119-cell seed agree with the paper.")


def check_singletons():
    cases=[
        ("left clip",{4,7,8,11,15,18,97,98},8,11,{8,11},10),
        ("packed right clip behind gap seven",{4,11,14,17,18,21,97,98},18,8,{11,14,17},4),
        ("first-block left-edge correction",{3,6,10,13,14,17,96,97},14,6,{3,6},None),
    ]
    for label,old,delimiter,singleton,input_block,preceding_gap in cases:
        assert all((b-a)%3 in (0,1) for a,b in zip(sorted(old),sorted(old)[1:]))
        tape=bytes(int(i!=0 and i not in old) for i in range(100))
        after,n,f,_,turn=transduce(tape)
        assert (after,n,f)==raw(tape) and not f and turn==delimiter
        total=n
        head=-1
        if after[1]==0:
            after,n,f,_,turn=transduce(after)
            assert n==3 and not f and turn==1
            total+=n
            head-=1
        holes=[head+i for i,bit in enumerate(after) if i and not bit]
        i=holes.index(singleton)
        assert i==0 or (singleton-holes[i-1])%3==1
        assert (holes[i+1]-singleton)%3==1
        actual_gap=None if i==0 else singleton-holes[i-1]
        assert actual_gap==preceding_gap
        print(f"{label}: {sorted(input_block)} -> [{singleton}], preceding gap {actual_gap}, {total} raw steps.")


def lane_blocks(tape,head):
    groups=[]
    for i,bit in enumerate(tape[1:],1):
        if bit:
            continue
        hole=head+i
        if groups and (hole-groups[-1][-1])%3==0:
            groups[-1].append(hole)
        else:
            groups.append([hole])
    return groups


def check_packing_despite_protected_mismatch():
    # Private seed supplied by the independent manuscript reviewer.
    holes={8,11,18,24,30,31,34,37,44,47,50}
    tape=bytes(int(i!=0 and i not in holes) for i in range(57))
    head=steps=0
    checkpoints={}
    while steps<=520:
        out,n,f,_,fold=transduce(tape)
        assert (out,n,f)==raw(tape) and not f
        checkpoints[steps]=(head+fold,lane_blocks(tape,head))
        tape,head,steps=out,head-1,steps+n
    assert steps==639
    root=checkpoints[96]
    assert root[1][1]==[15,18,21,24,27] and root[1][2][0]==34
    degree=4
    clock=(34-27-1)//3
    mismatch=next(i for i in range(degree+1) if bool(i&clock))
    assert clock==2 and mismatch==2<degree
    assert checkpoints[260][0]==12 and checkpoints[260][1][1]==[12,27]
    assert checkpoints[302][1][1]==[27]
    final_fold,groups=checkpoints[520]
    assert final_fold==28 and groups[1]==[24,27]
    assert groups[2][0]==28 and groups[1][0]-groups[0][-1]==25
    assert [21] in lane_blocks(tape,head)
    print("Protected mismatch: step 96 root span 5, B=2, j=2; step 520 packed span 2, left gap 25.")
    print("The step-639 return has one hole at 21, confirming right retreat (27-21)/3 = 2.")


if __name__=="__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--holdouts", type=Path)
    parser.add_argument("--database", type=Path)
    args = parser.parse_args()
    check_sources(args.holdouts, args.database)
    check_singletons()
    check_packing_despite_protected_mismatch()
