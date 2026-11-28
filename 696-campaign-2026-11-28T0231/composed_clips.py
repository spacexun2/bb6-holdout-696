"""Exact GF(2) checks for the two-clip valuation formulas in the second round."""

from pathlib import Path
import sys


PREVIOUS = Path(__file__).resolve().parent.parent / "696-campaign-2026-11-28T0015"
sys.path.insert(0, str(PREVIOUS))
from trace_wall_roots import advanced_word, factor


def solid(n, spacing=1):
    return sum(1 << (spacing*k) for k in range(n))


def right_then_left(word):
    """Return the surviving rebased word and the two retreat lengths."""
    span = word.bit_length()
    missing = word ^ solid(span)
    if not missing:
        return 0, span, 0
    low = (missing & -missing).bit_length()-1
    high = missing.bit_length()-1
    before_rebase = (word ^ (word << 1) ^ 1 ^ (1 << span))
    rebased = before_rebase >> low
    assert not before_rebase % (1 << low)
    assert (rebased & 1) and factor(rebased)[0] == 1+factor(missing)[0]
    assert before_rebase == missing ^ (missing << 1)
    return rebased, low, span-1-high


def endpoints_check():
    cases = packed = 0
    for span in range(2,13):
        for middle in range(1 << (span-2)):
            old = (1 << (span-1)) | (middle << 1) | 1
            projected, u, s = right_then_left(old)
            right_clip = (old ^ (old << 1) ^ 1) >> u
            left_clip = right_clip ^ (1 << (right_clip.bit_length()-1))
            assert left_clip == projected
            if projected:
                width = right_clip.bit_length()-projected.bit_length()
                assert width == s
            else:
                packed += 1
            cases += 1
    print(f"Two-end clip identities tested on {cases} words ({packed} all-packed).")


def ancestors_check():
    cases = 0
    for power in (2,4,8,16,32):
        for odd in (1,3,5,7):
            n = power*odd
            template = solid(odd, power)
            for r in range(1,power):
                R = r & -r
                old = (1 << (n-r)) ^ template
                assert factor(old)[0] == R
                quotient = factor(old)[1]
                for u in range(1,9):
                    required = factor(1 ^ (quotient << u))[0]-1
                    if u % R:
                        assert required == (u & -u)-1
                    else:
                        assert (required+1) % R == 0
                    if u == r == R:
                        assert required == power-R-1 + R*((odd // 2) % 2)
                    cases += 1
                for d in range(n-r, n-r+8):
                    required = factor((1 << d) ^ quotient)[0]
                    if d % R:
                        assert required == (d & -d)
                    else:
                        assert required % R == 0
                    cases += 1
                for a in range(R):
                    earlier = (1 << (n-r+1)) ^ advanced_word(quotient,R-a)
                    assert factor(earlier)[0] == 0
                    cases += 1
    print(f"General composed ancestor valuations tested on {cases} exact quotients.")


if __name__ == "__main__":
    endpoints_check()
    ancestors_check()
