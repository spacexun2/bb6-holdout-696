"""Replay the retained startup and forward examples without a candidate search."""

from pathlib import Path
import sys

from forward import even, profile, trace
from shadow import scalar

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "wave2" / "55875"))
from macro import decode_machine, exact
from trace import ORIGINAL, REPRESENTATIVE


def reflect(machine):
    return machine.translate(str.maketrans("LR", "RL"))


def startup():
    assert reflect(ORIGINAL) == "1LB0LF_0RC1LE_---1RD_1RE0RB_0LF0RD_1LD1LA"
    assert reflect(REPRESENTATIVE) == "1LB0RB_0RC1LE_---1RD_1RE0RB_0LF0RD_1LD1LA"
    delta = [
        i for i, (left, right) in enumerate(zip(ORIGINAL.split("_"), REPRESENTATIVE.split("_")))
        if left != right
    ]
    assert delta == [0] and ORIGINAL[:6] == "1RB0RF" and REPRESENTATIVE[:6] == "1RB0LB"
    rules = decode_machine(ORIGINAL)
    tape = set()
    state, head, previous = "A", 0, 0
    cases = [(15, "A", {-1, 1, 3}),
             (67, "E", {-1, 2, 4, 6, 8}),
             (100, "A", {-1, 1, 3, 5, 7, 9, 11})]
    for time, expected_state, offsets in cases:
        state, head = exact(rules, tape, head, state, time - previous)
        assert state == expected_state and {i - head for i in tape} == offsets
        previous = time
    print("Both table reflections match TM494; blank reaches P(2), C(4), P(6) at 15, 67, 100.")


def main():
    startup()
    orbit = trace(151)
    assert scalar(21) == 32 and scalar(32) is None and even(176) == (512, 4, 2)
    print("Constructed failures checked: 21 -> 32; E(176) = 512.")

    exponent = 108435
    q, remainder = divmod((1 << exponent) - 1739564, 4782969)
    assert remainder == 0
    value = 13406 + 36864 * q
    guards = ((1, 1, 0, 1, 0), (2, 1, 0, 1, 0),
              (1, 2, 0, 1, 0), (2, 1, 0, 2, 0))
    assert value != orbit[27] and profile(value, 4) == profile(orbit[27], 4) == guards
    for _ in range(12):
        value = scalar(value)
        assert value is not None
    assert value == 1 << exponent and scalar(value) is None
    print("Checkpoint 27: four matched even-round profiles; 12 scalar returns to 2^108435.")

    actual = int("28fca8f21deb389747596919f09ec32f954c128fbc931de957f912a07bc26", 16)
    value = int("2cf301c17e118eecaf953edbd474964c8ddefd8ab5e76b1b0a2f0e65d68fe", 16)
    assert actual == orbit[150] and value != actual
    assert actual.bit_length() == value.bit_length() == 242
    assert actual >> 239 == value >> 239 == 5
    assert profile(actual, 1) == profile(value, 1) == ((1, 1, 0, 1, 0),)
    for guard in ((1, 1), (2, 1), (2, 1)):
        value, v, a = even(value)
        assert (v, a) == guard
    assert value == 1 << 245 and even(value) is None
    print("Checkpoint 150: 242 bits, prefix 101, one matched profile; three even rounds to 2^245.")


if __name__ == "__main__":
    main()

