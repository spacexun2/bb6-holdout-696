"""Literal prefix and finite right-window checks for BB(6) holdout 696."""

import argparse
from hashlib import sha256
import json
from pathlib import Path

A, B, C, D, E, F = range(6)
RULES = (
    (1, 1, B), (1, -1, B),
    (1, -1, C), (0, 1, D),
    (0, -1, E), (1, -1, A),
    (0, 1, F), (1, 1, A),
    (1, -1, E), (0, -1, A),
    (0, 0, F), (0, 1, B),  # The F0 placeholder is never executed.
)
ENTRIES = (A, B, D, F)
ANCHOR_CLOCK = 9_224_817
READ_OFFSET = 118
TARGET_WIDTH = 143
EXPECTED_DIGEST = "e9c0e6ab0ffd703adabc771cbf81b3a28f53d62fdf4600845f271d45a4bc06e8"


def prefix():
    # Translate the known anchor's head to index zero. Reject before reading
    # beyond the claimed range, so no assumption about padding affects a result.
    origin = 4059
    tape = bytearray(origin + 144)
    head = record = origin
    state = A
    visits = f_reads = 0
    for _ in range(ANCHOR_CLOCK):
        assert 0 < head < len(tape)
        symbol = tape[head]
        assert (state, symbol) != (F, 0)
        if head == record - READ_OFFSET:
            visits += 1
            f_reads += state == F
        write, direction, state = RULES[2 * state + symbol]
        tape[head] = write
        head += direction
        record = max(record, head)
    assert (head, record, state, tape[head]) == (0, origin + 143, A, 0)
    assert (visits, f_reads) == (1096, 0)
    print(f"clocks 0..{ANCHOR_CLOCK - 1}: cut visits={visits}, F reads={f_reads}")
    print(f"anchor: clock={ANCHOR_CLOCK}, head={head - origin}, R={record - origin}, state=A")
    return bytes(tape[:record + 1])


def explore(anchor, width):
    words = [anchor[-width:]]
    index = {words[0]: 0}
    targets = []
    stops = cut_f0 = cut_f1 = longest = 0
    for word in words:
        row = []
        for state in ENTRIES:
            tape = bytearray(word) + bytearray(512)
            head, record = 0, width - 1
            for elapsed in range(512):
                symbol = tape[head]
                if state == F and head == record - READ_OFFSET:
                    cut_f0 += symbol == 0
                    cut_f1 += symbol == 1
                if state == F and symbol == 0:
                    stops += 1
                    row.append(None)
                    break
                write, direction, state = RULES[2 * state + symbol]
                tape[head] = write
                head += direction
                record = max(record, head)
                if head < 0:
                    elapsed += 1  # Count the exit move.
                    successor = bytes(tape[record - width + 1:record + 1])
                    if successor not in index:
                        index[successor] = len(words)
                        words.append(successor)
                    row.append(index[successor])
                    break
            else:
                raise ValueError(f"width {width}: excursion exceeded the 512-step bound")
            longest = max(longest, elapsed)
        targets.append(row)
    edges = 4 * len(words)
    assert edges == sum(map(len, targets))
    digest = sha256(b"\n".join(w.translate(BITS_TO_ASCII) for w in sorted(words))).hexdigest()
    stats = len(words), edges, edges - stops, stops, longest, cut_f0, cut_f1
    return stats, digest, words, targets


BITS_TO_ASCII = bytes.maketrans(b"\x00\x01", b"01")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only-143", action="store_true", help="Skip the smaller-width comparison")
    parser.add_argument("--certificate", type=Path, help="Export the width-143 words and successor indices")
    args = parser.parse_args()
    anchor = prefix()
    print("width windows edges returns stops longest cut_F0 cut_F1 sha256")
    widths = (TARGET_WIDTH,) if args.only_143 else range(119, TARGET_WIDTH + 1)
    for width in widths:
        stats, digest, words, targets = explore(anchor, width)
        print(width, *stats, digest)
        if width < TARGET_WIDTH:
            assert stats[-1] > 0
            continue
        assert stats == (1139, 4556, 4066, 490, 471, 0, 0) and digest == EXPECTED_DIGEST
        if args.certificate:
            packed = [sum(bit << i for i, bit in enumerate(word)) for word in words]
            args.certificate.write_text(json.dumps({"words": packed, "targets": targets}), encoding="ascii")


if __name__ == "__main__":
    main()
