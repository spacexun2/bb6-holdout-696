"""Construct two private source-aligned tapes that a fixed wall summary cannot separate."""

import argparse
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "696-campaign-2026-11-28T0015"))
from check_trip import raw, transduce


def full(word):
    return word ^ (word << 1)


def divide(word):
    quotient = word
    shift = 1
    while shift < word.bit_length():
        quotient ^= quotient << shift
        quotient &= (1 << (word.bit_length() - 1)) - 1
        shift *= 2
    assert full(quotient) == word
    return quotient


def cyclic9(word):
    result = 0
    while word:
        result ^= word & 511
        word >>= 9
    return result


def signature(word, width):
    span = word.bit_length()
    return span, word.bit_count(), word & ((1 << width) - 1), word >> (span - width), cyclic9(word)


def shift_family(width):
    """After the shared cut P has an odd word J and fresh right clock six."""
    shift = ((width + 7) // 8 + 1) * 8
    shift2 = shift + 25
    lanes = (shift2 + width + 31) // 8
    lanes |= 1
    span = 8 * lanes
    surviving = sum(3 << (8 * i) for i in range(lanes))
    deleted = 1 << (span - 2)
    delta = ((1 << shift) ^ (1 << shift2)) * 3
    delta ^= delta << 9
    assert (delta & deleted) == 0
    j = surviving ^ deleted
    altered_j = j ^ delta
    assert signature(j, width) == signature(altered_j, width)
    # Reverse the initial right cut of length two in each private tape.
    return span, (j, altered_j), tuple(divide((w << 2) ^ 1) for w in (j, altered_j))


def lane(word, end):
    return {end - 3 * i for i in range(word.bit_length()) if word >> i & 1}


def mask_at(tape, frame, lo, hi):
    return sum((not tape[p - frame]) << ((hi - p) // 3) for p in range(lo, hi + 1, 3))


def read_band(file):
    rows = {}
    for row in file.read_text(encoding="ascii").splitlines():
        number, _, _, successor, _, key = row.split()
        rows[int(number)] = int(successor), bytes(map(int, key))
    return rows


def trial(width, band):
    span, post_reset, incoming = shift_family(width)
    records = []
    for case, word in enumerate(incoming):
        p = lane(word, -2)
        q_end = min(p) - 4
        q = lane(0x11, q_end)
        head = min(q) - 12
        record, row = 216, 1031
        holes = {head, -1} | p | q
        tape = bytes(int(x not in holes) for x in range(head, 0)) + band[row][1]
        rows = {bits: number for number, (_, bits) in band.items()}
        turns, visible = [], []
        total, after_reset = 0, None
        checkpoint = None
        for _ in range(40):
            after, steps, f, atoms, stop = transduce(tape)
            assert (after, steps, f) == raw(tape)
            assert after is not None and all(head + pos > 40 for pos in f), (
                width, case, turns, visible, head, stop, f
            )
            at = head + stop
            new_head = head - 1
            new_record = max(record, at)
            total += steps
            if atoms:
                turns.append(at)
                if len(turns) == 1:
                    assert at == -1
                    new_p = post_reset[case]
                    assert mask_at(after, new_head, -8 - 3 * (new_p.bit_length() - 1), -8) == new_p
                    checkpoint = (at, 1, 19, signature(new_p, width))
                    after_reset = (total, new_head)
                elif len(turns) == 2:
                    assert at == -8 - 3 * (post_reset[case].bit_length() - 1)
                if len(turns) == 9:
                    assert at == -7 and len(visible) == 6
                    tip = -8
                    low = tip - 3 * (span - 1)
                    actual = mask_at(tape, head, low, tip)
                    assert tape[low - 4 - head] == tape[low - head] == tape[at - head] == 0
                    assert all(tape[x - head] for x in range(low - 3, low))
                    remaining = sum(not after[x - new_head] for x in range(low - 3, tip + 1, 3))
                    assert bool(actual == (1 << span) - 1) == (case == 0)
                    assert bool(remaining == 1) == (case == 0)
                    records.append((turns, visible, checkpoint, actual.bit_count(), remaining,
                                    (after_reset, (total - steps, head), (total, new_head), record)))
                    break
            at_suffix = new_record - 216 - new_head
            new_row = rows[(after + b"\0" * 217)[at_suffix:at_suffix + 217]]
            if new_row != row:
                assert new_row == band[row][0]
                visible.append(new_row)
            tape, head, record, row = after, new_head, new_record, new_row
        else:
            raise AssertionError("did not reach the predicted next right contact")
    assert records[0][:3] == records[1][:3]
    print(f"width={width} span={span} visible={records[0][1]} "
          f"pre-contact holes={records[0][3]}/{records[1][3]} "
          f"post-contact holes={records[0][4]}/{records[1][4]}")
    if width == 9:
        print("Raw checkpoints (reset, before next right fold, after it, right record):",
              records[0][5], records[1][5])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("band", type=Path)
    args = parser.parse_args()
    band = read_band(args.band)
    for width in (9, 24, 63, 129):
        trial(width, band)


if __name__ == "__main__":
    main()
