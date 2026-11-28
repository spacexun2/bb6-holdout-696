"""Check and summarize a complete tagged replay."""

import argparse
from collections import Counter, defaultdict
import csv
from pathlib import Path


EXPECTED_END = (12_000_000, 75_591_826_694_092, 87, 273, 8)


def table(path):
    with path.open(encoding="ascii", newline="") as file:
        return list(csv.DictReader(file, delimiter="\t"))


def relative_type(neighbor):
    return neighbor.split("-")[0]


def clock(gap):
    return (gap-1)//3 if gap>0 and gap%3==1 else -1


def phases(archive):
    expected = ["end", *map(str, EXPECTED_END), "trip cap"]
    last = archive.read_text(encoding="ascii").splitlines()[-1].split("\t")
    assert last == expected, last
    return EXPECTED_END


def old_stock(old, end, out):
    anchors = [a for a in old if a["event"] == "anchor"]
    latest = [a for a in old if a["event"] == "end"]
    deleted = [a for a in old if a["event"].startswith("deleted")]
    labels = [f"old-{i}" for i in range(1,42)]
    assert [a["id"] for a in anchors] == labels
    assert [a["id"] for a in latest] == labels and not deleted
    assert all(int(a["trip"]) == end[0] and int(a["steps"]) == end[1] for a in latest)
    checkpoints = defaultdict(list)
    for row in old:
        checkpoints[row["trip"]].append(row["id"])
    assert all(ids==labels for ids in checkpoints.values())
    assert all(int(a["weight"]) > 1 and int(a["right"]) < int(b["right"])
               for b, a in zip(anchors, latest))
    print(f"Old stock: 41/41 still separate at {len(checkpoints)} audited checkpoints. "
          "Deletes: 0. Merges: 0.")
    with out.open("w", encoding="utf-8", newline="\n") as file:
        print("# The 41 old blocks on the actual blank prefix", file=file)
        print(f"\nEnd of replay after **{end[0]:,} complete trips** and "
              f"**{end[1]:,} successful raw-equivalent steps**. Every listed lineage remained "
              "a separate maximal group. The evidence applies to this recorded prefix.\n", file=file)
        print("| Label | Seed interval | End interval | End holes | Complete passes | Left cuts | "
              "Right cuts | Fresh-marker clips | Outcome |", file=file)
        print("| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- |", file=file)
        for before, after in zip(anchors,latest):
            print(f"| {after['id']} | [{before['left']}, {before['right']}] | "
                  f"[{after['left']}, {after['right']}] | {after['weight']} | {after['passes']} | "
                  f"{after['left_cuts']} | {after['right_cuts']} | {after['marker_clips']} | "
                  "Survives through endpoint |", file=file)
        print("\nThe leading label alone interacted with the fresh-marker correction in this "
              "prefix. The rightmost old labels remained bulk groups even after repeated contact "
              "with neighboring groups. Every right endpoint finished farther left than it "
              "began. The observation supplies no bound on a future deletion time. The seed "
              "includes the one straddling block as old-41.\n", file=file)
        print("[Full checkpoints](replay-old.tsv) · [Observer](track.cpp) · [Replay checkpoints](replay.log)", file=file)


def strong_state(event):
    return (event["row"], relative_type(event["left_neighbor"]), relative_type(event["right_neighbor"]),
            event["r"], event["s"], clock(event["left_gap"]), clock(event["right_gap"]),
            event["left9"], event["right9"], event["cyclic9"], event["span"] % 16,
            event["full"] % 16, event["left_neighbor_tail9"], event["right_neighbor_head9"])


def coarse_state(event):
    return (relative_type(event["left_neighbor"]), relative_type(event["right_neighbor"]),
            event["r"], event["s"], clock(event["left_gap"]), clock(event["right_gap"]),
            event["span"] % 8)


def count_successors(groups, projection):
    states = [projection(event) for group in groups for event in group]
    histogram = Counter(states)
    outgoing = defaultdict(set)
    for group in groups:
        for here, there in zip(group,group[1:]):
            outgoing[projection(here)].add(projection(there))
    return len(histogram), len(states)-len(histogram), sum(len(children)>1 for children in outgoing.values())


def new_handoffs(handoffs):
    grouped = defaultdict(list)
    for row in handoffs:
        for key in ("pulse", "cut", "lo", "hi", "span", "weight", "left_gap", "right_gap", "left9",
                    "right9", "cyclic9", "full", "prior_right_age", "lefts_since_right", "last_left_age",
                    "left_neighbor_tail9", "right_neighbor_head9"):
            row[key] = int(row[key])
        grouped[row["id"]].append(row)
    assert list(grouped) == [f"new-{i}" for i in range(1,9)]
    outer = []
    first_handoffs = []
    for label, group in grouped.items():
        assert group[0]["event"] == "birth"
        home, right_rows, actual = group[0], [], []
        tip = home["hi"]
        previous = None
        for event in group:
            if event["event"] != "right":
                assert event["hi"] == tip
                continue
            assert event["hi"] < tip and (tip-event["hi"])%3==0
            event["r"] = (tip-event["hi"])//3
            event["s"] = clock(event["right_gap"])-event["r"]
            assert event["r"]>0
            tip = event["hi"]
            if event["hi"] < event["cut"]:
                right_rows.append(event)
                if event["right_neighbor"].startswith("new-"):
                    actual.append(event)
            if (previous is not None and previous["r"]==2 and previous["s"]==4
                    and previous["right_neighbor"]==event["right_neighbor"]
                    and event["prior_right_age"]==6 and actual and actual[-1] is event):
                assert event["weight"]>1 or event["left_gap"]!=1
            previous = event
        outer.append(actual)
        if actual:
            first_handoffs.append((label,actual[0]["r"],actual[0]["s"]))
        local = [strong_state(a) for a in actual]
        first_repeat = next((i for i,state in enumerate(local,1) if state in local[:i-1]), None)
        print(f"{label}: {len(group)} recorded edits including birth, {len(right_rows)} exterior "
              f"right folds, {len(actual)} against tagged new neighbors, max observed edit span "
              f"{max(row['span'] for row in group)}, first strict repeat {first_repeat}.")
    print("First inter-cohort retreats and spacings:", first_handoffs)
    print("All logged exterior real pair handoffs:", sum(map(len,outer)))
    print("Strong projection (distinct, repetitions, observed branching states):",
          count_successors(outer,strong_state))
    print("Coarse projection (distinct, repetitions, observed branching states):",
          count_successors(outer,coarse_state))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prefix", type=Path)
    parser.add_argument("generated_old_table", type=Path)
    args = parser.parse_args()
    base = args.prefix
    end = phases(base.with_suffix(".log"))
    print(f"Replay end: {end}")
    old_stock(table(base.with_name(base.name + "-old.tsv")), end, args.generated_old_table)
    new_handoffs(table(base.with_name(base.name + "-handoffs.tsv")))


if __name__ == "__main__":
    main()
