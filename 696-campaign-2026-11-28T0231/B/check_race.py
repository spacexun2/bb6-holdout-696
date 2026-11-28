"""Replay the paired-reset race collision from the original #696 table."""

from dataclasses import dataclass
from time import monotonic


# Rows A through F, reading 0 then 1: (write, move, next state).
RULE = (
    (1, 1, 1), (1, -1, 1),
    (1, -1, 2), (0, 1, 3),
    (0, -1, 4), (1, -1, 0),
    (0, 1, 5), (1, 1, 0),
    (1, -1, 4), (0, -1, 0),
    None, (0, 1, 1),
)


@dataclass(frozen=True)
class Trip:
    start: int
    end: int
    left: int
    holes: tuple[int, ...]
    after: tuple[int, ...]
    turn_step: int
    turn: int

    @property
    def deep(self):
        return self.turn != self.left


class Replay:
    def __init__(self):
        self.deadline = monotonic() + 60
        self.total = 0

    def trips(self, seed_holes, right, deep_trips):
        ones = set(range(1, right)) - set(seed_holes)
        head = left = state = steps = deep = 0

        def holes_from(start):
            return tuple(p for p in range(start, max(ones) + 3) if p not in ones)

        while deep < deep_trips:
            start = steps
            holes = holes_from(left)
            turn = None
            turn_step = None
            while head >= left:
                if self.total >= 35_000_000 or monotonic() >= self.deadline:
                    raise TimeoutError(f"Replay budget at {self.total:,} raw transitions")
                bit = int(head in ones)
                assert state != 5, ("F reached in an ordinary witness", steps, head, bit)
                if turn is None and state == 1 and bit == 0:
                    turn = head - 1
                    turn_step = steps
                write, direction, state = RULE[2 * state + bit]
                if write:
                    ones.add(head)
                else:
                    ones.discard(head)
                head += direction
                steps += 1
                self.total += 1
            assert state == 0 and head == left - 1 and turn is not None
            trip = Trip(start, steps, left, holes, holes_from(head), turn_step, turn)
            yield trip
            deep += trip.deep
            left = head


def block_at(holes, point):
    first = last = holes.index(point)
    while first > 1 and (holes[first - 1] - point) % 3 == 0:
        first -= 1
    while last + 1 < len(holes) and (holes[last + 1] - point) % 3 == 0:
        last += 1
    return holes[first:last + 1]


def signature(block):
    result = 0
    for hole in block:
        result ^= 1 << (((block[-1] - hole) // 3) % 9)
    return result


def race_state(holes, left_edge, right_edge):
    left_block = block_at(holes, left_edge)
    right_block = block_at(holes, right_edge)
    alpha = holes[holes.index(left_block[0]) - 1]
    beta = holes[holes.index(right_block[-1]) + 1]
    gaps = (left_block[0] - alpha, right_block[0] - left_block[-1], beta - right_block[-1])
    assert all(gap % 3 == 1 for gap in gaps)
    return alpha, left_block, right_block, beta, tuple((gap - 1) // 3 for gap in gaps)


def family_instance(replay, power, delta):
    assert power >= 4 and power & (power - 1) == 0 and delta >= 3 and delta % 9 == 0
    b = 3 * power + 18
    v = b + 1 + 3 * power
    beta = v + 1
    reserve_start = beta + 3 * (2 * power + delta)
    spacing = 3 * (power + 1) + 1
    walls = tuple(reserve_start + spacing * j for j in range(power + 1))
    common = (5, b, b + 1, v, beta, *(p for q in walls for p in (q, q + 1)))
    root_states = []
    exterior_signatures = []
    print(f"P={power}, separation delta={delta}, initial shared age={power + 1}")
    for early in (True, False):
        outer_spacing = power - 2 + (0 if early else delta)
        second = beta + 3 * outer_spacing
        all_trips = tuple(replay.trips((*common, second), walls[-1] + 2, power + 3))
        deep = tuple(trip for trip in all_trips if trip.deep)
        far_turns = walls[:power - int(early)]
        last_turns = (v - 3, b - 3) if early else (b - 3,)
        expected_turns = (b, v, *far_turns, *last_turns)
        assert tuple(t.turn for t in deep) == expected_turns

        root = race_state(deep[1].holes, b - 3, v)
        assert root == (5, (b - 3,), (v,), beta, (power + 3, power + 1, 0))
        root_states.append(root)
        exterior = block_at(deep[1].holes, beta)
        assert exterior == (beta, second, walls[0])
        exterior_signatures.append(signature(exterior))

        after_right = race_state(deep[2].holes, b - 3, v - 3)
        assert after_right == (
            5, (b - 6, b - 3), (v - 3,), second,
            (power + 2, power, 1 + outer_spacing),
        )
        if early:
            candidate = race_state(deep[-2].holes, b - 3, v - 3)
            solid = tuple(range(v - 3 * power, v, 3))
            assert candidate[2] == solid and candidate[4][1:] == (1, 0)

        middle = deep[-1]
        right_at_middle = block_at(middle.holes, b - 2)
        assert right_at_middle == ((b - 2,) if early else (b - 2, v - 3))
        seam_index = middle.after.index(b - 9)
        new_seam = middle.after[seam_index:seam_index + 2]
        assert new_seam == (b - 9, beta if early else v - 3)
        assert (new_seam[1] - new_seam[0]) % 3 == (2 if early else 1)
        print(
            f"  {'early' if early else 'late'}: wall {beta} -> {second}; "
            f"ages {after_right[-1]}; last local cuts {last_turns}; "
            f"middle right block {right_at_middle}; outgoing gap {new_seam}; "
            f"{middle.end:,} raw transitions"
        )
        if power == 4 and delta == 9:
            print("    (start, first B0 step, left, turn, end) through the latest middle cut:")
            for t in all_trips:
                print(f"    {(t.start, t.turn_step, t.left, t.turn, t.end)}")
    assert root_states[0] == root_states[1]
    assert exterior_signatures[0] == exterior_signatures[1]


if __name__ == "__main__":
    replay = Replay()
    for power, delta in ((4, 9), (8, 9), (16, 18), (32, 9), (64, 27)):
        family_instance(replay, power, delta)
    print(f"Verified five paired instances, {replay.total:,} raw transitions in total.")
