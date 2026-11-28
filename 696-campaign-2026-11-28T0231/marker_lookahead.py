"""Construct oriented paired roots whose next marker needs deep exterior data."""

from dataclasses import dataclass
from time import monotonic

from cascade_replay import raw, transduce
from cyclic_signature import summary
from trace_wall_roots import factor


@dataclass(frozen=True)
class Family:
    power: int

    @property
    def middle(self):
        return 3*self.power+27

    @property
    def last_right(self):
        return self.middle+3*self.power+10

    @property
    def marker(self):
        return self.last_right+7

    @property
    def body(self):
        return self.power+20

    @property
    def far(self):
        outside = self.marker+3*(2*self.body-2+2*(self.power+9))
        return tuple(outside+j*(3*(self.power+6)+1) for j in range(self.power+3))

    def exterior(self, later):
        return tuple(sorted((self.power-5 + (18 if later else 0), *range(0,2*self.body,2),
                             (self.far[0]-self.marker)//3)))

    def tape(self, later):
        b,v = self.middle,self.last_right
        marks = {0,5,b,b+1,v-3,v}
        marks.update(self.marker+3*j for j in self.exterior(later))
        for start in self.far:
            marks.update((start,start+1))
        return bytes(int(i not in marks) for i in range(self.far[-1]+2))


def replay(profile, later, deadline):
    tape = profile.tape(later)
    power,b,v = profile.power,profile.middle,profile.last_right
    far = profile.far
    if later:
        turns = [b,*far[:2],v,*far[2:power+2],b-3]
    else:
        turns = [b,*far[:2],v,*far[2:power+1],v-12,b-3]
    h = 0
    steps = 0
    used = 0
    while used < len(turns):
        assert monotonic()<deadline and steps<30_000_000
        nxt,n,fs,atoms,stop = transduce(tape)
        assert (nxt,n,fs) == raw(tape)
        assert nxt is not None and not fs
        if atoms:
            coordinate = h+stop-1
            assert coordinate == turns[used], (power,later,used,coordinate,turns[used])
            if coordinate == v:
                assert [j for j in range(v-9,v+2) if not tape[j-h]] == [v-9,v-6,v-3,v,v+1]
                gap = next(j for j in range(v+2,len(tape)+h) if not tape[j-h])-(v+1)
                assert gap == 3*(power-5+(18 if later else 0))
            used += 1
        tape = nxt
        h -= 1
        steps += n
    end = b-15
    seen = [j for j in range(end,v+2) if not tape[j-h]]
    expected = v-12 if later else v-8
    assert seen[:2] == [end,expected]
    return steps,expected-end


def main():
    deadline = monotonic()+70
    total = 0
    for power in (8,16,32,64):
        family = Family(power)
        early,late = (family.exterior(False),family.exterior(True))
        old_a,old_b = (sum(1 << j for j in holes) for holes in (early,late))
        assert len(early)==len(late) and early[-1]==late[-1]
        assert factor(old_a)[0] == factor(old_b)[0] == 1
        assert summary(old_a,9) == summary(old_b,9)
        k = (power-5+1)//2
        assert early[:k]==late[:k] and early[-k:]==late[-k:]
        s,a = replay(family,False,deadline)
        t,b = replay(family,True,deadline)
        assert a == 3*power+17 and b == 3*power+13
        total += s+t
        assert total < 35_000_000
        print(f"P={power}: {k} identical holes at each exterior end, "
              f"new gaps {a} and {b}, {s+t:,} raw transitions.",flush=True)
    print(f"All {total:,} raw transitions agree with the independent macro replay.")


if __name__ == "__main__":
    main()
