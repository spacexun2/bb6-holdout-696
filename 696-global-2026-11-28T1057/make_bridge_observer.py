"""Generate an instrumented copy of our existing bounded observer in the build cache."""

from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
PREVIOUS=HERE.parent/"696-global-2026-11-28T1030"


def insert(source, old, new):
    if source.count(old)!=1:
        raise ValueError(f"Observer baseline changed at {old!r}")
    return source.replace(old,new)


def generate(output):
    source=(PREVIOUS/"observe.cpp").read_text(encoding="utf-8")
    engine=HERE.parent/"696-campaign-2026-11-28T0426"/"steady_trip.cpp"
    source=insert(source,'#include "../696-campaign-2026-11-28T0426/steady_trip.cpp"',
                  f'#include "{engine.as_posix()}"')
    line='    require(binary.good() && candidates.good(),"cannot open observation outputs");'
    source=insert(source,line,line+r'''
    std::ofstream bridges(prefix+"-bridges.tsv");
    require(bridges.good(),"cannot open bridge trace");
    bridges << "trip\ttag\ttip\tretreat\tclock\tlastLeft\twidth\tword\n";
''')
    line='                    tag.lastDefect=span<=120 ? smallDefect(tape,tag) : -1;'
    source=insert(source,line,r'''
                    const int lastLeft=tag.left.empty() ? -1 : tag.left.back().age;
                    bridges << trip << '\t' << tag.id << '\t' << tag.hi << '\t' << rr
                            << '\t' << tag.clock << '\t' << lastLeft << '\t' << span << '\t';
                    if (lastLeft==0 && span<=120) bridges << stockWord(tape,tag);
                    bridges << '\n';
'''+line)
    output.write_text(source,encoding="utf-8")


if __name__=="__main__":
    generate(Path(sys.argv[1]))
