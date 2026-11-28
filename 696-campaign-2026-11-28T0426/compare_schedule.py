"""Compare the effective exterior writes in the first two actual source periods."""

import csv
from pathlib import Path


def periods(path):
    with path.open(encoding="ascii", newline="") as file:
        rows = list(csv.DictReader(file, delimiter="\t"))
    periods = []
    current = None
    for row in rows:
        a, b, depth = (int(row[k]) for k in ("from_row", "to_row", "outward_turn_depth"))
        if (a,b) == (1033,1034):
            if current is not None:
                periods.append(current)
            current = []
        else:
            assert current is not None
            current.append((a,b,depth,int(row["trip"]),int(row["steps"])))
    assert len(periods) >= 2 and current == []
    return periods


def compare(path):
    first, second = periods(path)
    phases = lambda p: [(a,b) for a,b,d,*_ in p if d < 0] + [(1033,1034)]
    assert phases(first) == phases(second) and len(phases(first)) == 31
    print("Both measured periods have the same 31 visible source actions.")
    for width in (4,8,16,64,128,512,4096):
        schedules = [[(a,b,d) for a,b,d,*_ in p if d < width] for p in (first,second)]
        counts = [sum(d >= 0 for _,_,d in s) for s in schedules]
        print(f"Width {width:4}: {counts[0]:3} vs {counts[1]:3} exterior changes; "
              f"same projected schedule: {schedules[0] == schedules[1]}")
        assert (schedules[0] == schedules[1]) == (width == 4)
    local = [[e for e in p if e[0] == 1004 and 0 <= e[2] < 8] for p in (first,second)]
    assert local == [[],[(1004,1004,5,2278105,2724866658687)]]
    print("Only the second period turns at exterior index 5 while the common source is at row 1004.")

def compare_six(path):
    sequence = periods(path)
    assert len(sequence) == 6
    paths = {tuple((a,b) for a,b,d,*_ in period if d < 0) for period in sequence}
    assert len(paths) == 1 and len(next(iter(paths))) == 30
    assert [sum(a == b == 1004 and d == 5 for a,b,d,*_ in period) for period in sequence] == [0,1,0,0,0,0]
    for width,expected in ((4,1),(8,2),(16,5),(48,6),(4096,6)):
        masks = {tuple((a,b,d) for a,b,d,*_ in period if d < width) for period in sequence}
        assert len(masks) == expected
        print(f"Across six periods, width {width:4} has {len(masks)} distinct projected schedules.")


if __name__ == "__main__":
    compare(Path(__file__).with_name("schedule.tsv"))
    compare_six(Path(__file__).with_name("schedule-six.tsv"))
