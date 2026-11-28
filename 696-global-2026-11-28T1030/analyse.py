"""Finite diagnostics for all three global approaches, on the same true prefix."""

from collections import Counter, defaultdict
import argparse
import csv
import gzip
from hashlib import sha256
from pathlib import Path
from struct import iter_unpack


def open_data(path, mode, **kwargs):
    if path.exists():
        return path.open(mode, **kwargs)
    return gzip.open(str(path)+".gz",mode,**kwargs)


def table(path):
    with open_data(path,"rt",encoding="ascii",newline="") as source:
        return list(csv.DictReader(source, delimiter="\t"))


def lowbit(n):
    assert n>0
    return n & -n


def kernel_counts(data, depth=13, common=256):
    """Equal prefix lengths allow rigorous finite lower bounds on the full kernel."""
    assert len(data)>=(1<<depth)*common
    union = set()
    levels = []
    for e in range(depth+1):
        stride = 1<<e
        words = {data[r:r+stride*common:stride] for r in range(stride)}
        assert all(len(word)==common for word in words)
        levels.append(len(words))
        union.update(words)
    return levels,len(union)


def turns(path):
    compressed = {key:bytearray() for key in (
        "fold kind", "absolute position mod 3", "absolute position mod 8",
        "moving-cut position mod 8", "distance-from-head capped at 63", "source pulse")}
    with open_data(path,"rb") as packed:
        data = packed.read()
    assert len(data)==(1<<21)*16
    print("Turn stream SHA-256:",sha256(data).hexdigest())
    for q,c,head,k in iter_unpack("<iiii",data):
        compressed["fold kind"].append(k&3)
        compressed["absolute position mod 3"].append(q%3)
        compressed["absolute position mod 8"].append(q%8)
        compressed["moving-cut position mod 8"].append((q-c)%8)
        compressed["distance-from-head capped at 63"].append(min(q-head,63))
        compressed["source pulse"].append(k>>2)
    for key,word in compressed.items():
        levels,union=kernel_counts(bytes(word))
        print(f"{key}: levels 0–13 {levels}; union {union}")


def unpack_age(row):
    b, a, n = (int(row[k]) for k in ("clock","age","span"))
    edits = [tuple(map(int,item.split(":"))) for item in row["left_edits"].split(",") if item]
    return b,a,n,edits


def check_geometry(b,a,edits):
    assert a==b
    for (old,r,s),(new,_,_) in zip(edits,edits[1:]):
        assert new-old==r+s
    if edits:
        age,r,s=edits[-1]
        assert b-age+1==r+s


def last_test(b,n,edits):
    # The isolated-lane and last-clip valuation test, before the ancestry cascade.
    if not edits:
        return lowbit(n)==b+1
    last=edits[-1][0]
    return lowbit(n)>b+1 if last==0 else lowbit(n)==b-last+1


def cascade(b,n,edits):
    if not last_test(b,n,edits):
        return "last valuation"
    if not edits:
        return "match (no left cut)"
    for i in range(len(edits)-1,0,-1):
        a,r,s=edits[i-1]
        previous=r+s
        required=lowbit(edits[i][1])
        # The first left clip could have been immediate. Then its output is
        # even, so the first inter-cut delay is strictly less than valuation.
        if i==1 and a==0:
            if not previous<required:
                return "immediate-first correction"
        elif previous!=required:
            return "inter-left dyadic clock"
    first,retreat,_=edits[0]
    if first and first!=lowbit(retreat):
        return "first left age"
    return "match (immediate first)" if first==0 else "match (positive first)"


def first_mismatch(word, clock):
    return next((i for i in range(word.bit_length()-1)
                 if bool(word >> i & 1) != ((i & clock)==0)), None)


def divide_pass(result):
    """Exact finite division by 1+X, reconstructing one coefficient at a time."""
    q=0
    prev=0
    for j in range(result.bit_length()-1):
        prev ^= (result >> j) & 1
        q |= prev << j
    assert (q ^ (q << 1)) == result
    return q


def synthesize_packed_root(clock, span, edits):
    word=(1 << span)-1
    following=clock
    for j in range(len(edits)-1,-1,-1):
        age,_,_=edits[j]
        for _ in range(following-age):
            word=divide_pass(word)
        d=span-sum(r for _,r,_ in edits[j:])
        word ^= 1 << d
        following=age
    for _ in range(following):
        word=divide_pass(word)
    return word


def check_algebra_examples():
    for clock,n,edits in ((14,24,[(1,1,1),(3,2,2),(7,4,4)]),
                          (6,88,[(0,2,5)])):
        check_geometry(clock,clock,edits)
        assert cascade(clock,n,edits).startswith("match")
        root=synthesize_packed_root(clock,n,edits)
        assert root.bit_count()%2 and first_mismatch(root,clock) is None
        if edits[0][0]:
            assert ((root.bit_length()-1) & clock)==0
        word=root
        at=0
        for age,_,s in edits:
            for _ in range(age-at):
                word ^= word << 1
            degree=word.bit_length()-1
            word ^= 1 << degree
            assert degree-(word.bit_length()-1)==s
            at=age
        for _ in range(clock-at):
            word ^= word << 1
        assert word==(1<<n)-1
        print(f"Model example: clock {clock}, packed span {n}, root {root:#x}, edits {edits}.")


def seed_checks(events, stock):
    prior = {}
    for left, right in zip(stock,stock[1:]):
        gap = int(right["left"])-int(left["right"])
        assert gap>0 and gap%3==1
        clock = (gap-1)//3
        word = int(left["word_hex"],16)
        prior[int(left["tag"])] = (clock,first_mismatch(word,clock))
    unrooted=[row for row in events if int(row["clock"])<0]
    assert len(unrooted)==9
    companion = None
    results = []
    for row in unrooted:
        tag,trip = int(row["tag"]),int(row["trip"])
        if tag in prior:
            b,difference = prior[tag]
            assert difference is not None and difference==int(row["trailing"])
            results.append((tag,trip,b,difference))
        else:
            # This crossing word was logged from two independent fifth/fourth
            # segment views. The exact 15-bit mask fits their overlapping ends.
            base = Path(__file__).resolve().parent.parent
            exports = table(base/"696-campaign-2026-11-28T0630"/"source-census.tsv")
            raw = table(base/"696-campaign-2026-11-28T0710"/"replay-handoffs.tsv")
            export = next(r for r in exports if r["kind"]=="export" and r["word_hex"]=="440d")
            handoffs = [r for r in raw if r["id"]=="new-1" and r["event"]=="right"]
            index = next(i for i,r in enumerate(handoffs) if int(r["trip"])==trip+1)
            root, target = handoffs[index-1:index+1]
            assert root["trip"]==export["completed"] and int(root["hi"])==int(export["hi"])
            word = int(export["word_hex"],16)
            b = (int(root["right_gap"])-1)//3
            assert word&511==int(root["right9"]) and word.bit_length()==int(root["span"])
            assert int(target["prior_right_age"])==b
            difference = first_mismatch(word,b)
            assert tag==42 and companion is None and difference==int(row["trailing"])
            companion=(tag,trip,b,difference)
    print("First old-anchor cuts (tag, trip, seed clock, predicted retreat):",results)
    print("First exported companion recovered from prior exact outlet:",companion)


def classify(path, stock):
    events=table(path)
    tally=Counter()
    details=defaultdict(list)
    full_shapes=[]
    from_root=Counter()
    hist=Counter()
    rooted_protected=Counter()
    for row in events:
        b,a,n,edits=unpack_age(row)
        assert int(row["trailing"])<n
        if b<0:
            result="no traced prior right reset"
        else:
            check_geometry(b,a,edits)
            root_span, mismatch = (int(row[k]) for k in ("root_span","root_mismatch"))
            assert n==root_span+b-sum(s for _,_,s in edits)
            if 0<=mismatch<root_span-1:
                assert mismatch==int(row["trailing"])
                rooted_protected[mismatch]+=1
            result=cascade(b,n,edits)
        tally[result]+=1
        if result.startswith("match"):
            effective = root_span - int(bool(edits and edits[0][0]==0))
            if 0 <= mismatch < effective:
                from_root["template refutes schedule survivor"]+=1
                hist[mismatch]+=1
            else:
                from_root["template also matches"]+=1
                details[result].append((int(row["trip"]),int(row["tag"]),b,n,edits,root_span,mismatch))
        if row["word_hex"]!="-":
            w=int(row["word_hex"],16)
            assert w.bit_length()==n and w&1 and w.bit_count()<n
            assert n-w.bit_count()==int(row["defect"])
            full_shapes.append(w)
    bins=Counter(int(row["clock"]) for row in events if int(row["clock"])>=0)
    print("Gap-four samples:",len(events),"; exact small words:", len(full_shapes))
    print("Gap-four classes:",sorted(tally.items()))
    print("Distinct traced right clocks:",len(bins),"; max:",max(bins,default=-1))
    print("Gap-four cuts with a strictly protected mismatch:",sum(rooted_protected.values()),
          "; largest index:",max(rooted_protected,default=-1))
    print("Right-root template on schedule survivors:",sorted(from_root.items()))
    print("First differing root coefficient on these rejections:",sorted(hist.items()))
    for key,examples in sorted(details.items()):
        print(key,":",len(examples),"matches after both tests. Examples",examples[:6])
    seed_checks(events,stock)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prefix",type=Path)
    args=parser.parse_args()
    prefix=str(args.prefix)
    stock=table(Path(prefix+"-stock.tsv"))
    assert len(stock)==41
    assert all(int(row["word_hex"],16).bit_length()==
               (int(row["right"])-int(row["left"]))//3+1 for row in stock)
    turns(Path(prefix+"-turns.bin"))
    classify(Path(prefix+"-candidates.tsv"),stock)
    print("Verified all 41 exact seed polynomials.")
    check_algebra_examples()


if __name__=="__main__":
    main()
