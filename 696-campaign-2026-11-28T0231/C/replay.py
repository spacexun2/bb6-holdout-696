"""Replay the first #696 episode on blank and six synthetic boundaries."""

MACHINE = "1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB"
TABLE = dict(zip((s + b for s in "ABCDEF" for b in "01"),
                 (row[i:i+3] for row in MACHINE.split("_") for i in (0, 3)),
                 strict=True))


def step(tape, head, state):
    read = state + tape.get(head, "0")
    instruction = TABLE[read]
    if instruction == "---":
        return read, head, None
    write, direction, next_state = instruction
    tape[head] = write
    return read, head + (1 if direction == "R" else -1), next_state


def episode(tape, head):
    state = "F"
    contacts = []
    transitions = 0
    for _ in range(40):
        if state == "F":
            contacts.append(head)
        last, head, state = step(tape, head, state)
        if state is not None:
            transitions += 1
        if state in (None, "A", "C"):
            return last, transitions, head, state, contacts
    raise AssertionError("episode exceeded replay budget")


def replay(extras, wall_gap, tail, expected, visits, continue_after=False):
    # Head is B at coordinate 0. The previous hole is at -1 and q is at 1.
    right = "10" + "".join("1" * (3 * e + 2) + "0" for e in extras)
    right += "1" * (wall_gap - 1) + "0" + tail
    tape = {position: cell for position, cell in enumerate(right) if cell == "1"}

    _, head, state = step(tape, 0, "B")
    _, head, state = step(tape, head, state)
    assert (head, state) == (2, "F")
    last, transitions, head, state, contacts = episode(tape, head)
    assert (last, transitions, head) == expected
    assert contacts == visits
    print(f"extras={extras} wall={wall_gap}: F visits {contacts}, "
          f"{last} at t={transitions}, endpoint head={head}, state={state}")

    if continue_after:
        later = []
        for _ in range(4):
            read, head, state = step(tape, head, state)
            later.append(read)
        assert (later, head, state) == (["A0", "B1", "D0", "F0"], 8, None)
        print(f"  after the D1 exit, a separate episode reaches F0 at {head}")


def replay_blank_entry():
    tape = {}
    head, state = 0, "A"
    leftmost = 0
    start_time, start_tape = 0, {}
    for time in range(100):
        if state == "F":
            break
        _, head, state = step(tape, head, state)
        if head < leftmost:
            leftmost = head
            if state == "A":
                start_time, start_tape = time + 1, tape.copy()

    assert (time, head, state, start_time) == (82, 4, "F", 70)
    # Holes 1 and 3 define the entry gap. S = {3}; the next hole is at 8.
    assert "".join(start_tape.get(p, "0") for p in range(1, 9)) == "01011110"
    assert episode(tape, head) == ("D1", 3, 7, "A", [4])
    print("blank: F at step 82, q=3, S={3}, wall gap 5; D1 puts A at 7 on step 85")


if __name__ == "__main__":
    replay([], 1, "", ("F0", 0, 2), [2])
    replay([0, 0, 0], 1, "1011", ("F0", 9, 11), [2, 5, 8, 11])
    replay([0, 0], 2, "111", ("B0", 8, 8), [2, 5, 8])
    replay([0, 1, 0], 2, "010", ("D1", 6, 8), [2, 5])
    replay([0], 5, "", ("D1", 6, 8), [2, 5])
    replay([], 4, "100", ("D1", 3, 5), [2], continue_after=True)
    replay_blank_entry()
