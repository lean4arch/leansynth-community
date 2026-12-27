"""Check the published RTL measurements and reproduce the bilingual TT figures."""

import argparse
import csv
from html import escape
from pathlib import Path
from statistics import mean

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ASSETS = ROOT / "docs/assets"
PERIODS = {8, 12, 16, 20, 32, 64}
MODES = ("full", "exact", "calibrate", "archive", "off")
# Fixed axis limits keep the two language editions directly comparable.
AXES = {
    "AddModule": ((1200, 1700, 2200, 2700), (0, 9, 18, 27)),
    "RotateLeftShiftModule": ((3797, 3800, 3803, 3806, 3809), (1.5, 1.65, 1.8, 1.95)),
    "priority": ((1250, 1400, 1550, 1700), (1, 3.5, 6, 8.5)),
    "router": ((465, 480, 495, 510), (1.2, 1.6, 2, 2.4)),
}
SINGLE = ("ConditionalZeroModule", "int2float")
DESIGNS = set(AXES).union(SINGLE)


def read(table):
    with (HERE / (table + ".csv")).open(encoding="utf8", newline="") as f:
        return list(csv.DictReader(f))


def check(test, message):
    if not test:
        raise ValueError(message)


def frontier(rows, prefix):
    points = {(float(r[prefix + "area"]), float(r[prefix + "tt_ns"])) for r in rows}
    result = []
    for area, delay in sorted(points):
        if not result or delay < result[-1][1]:
            result.append((area, delay))
    return result


def check_tables(metrics):
    for name in ("README.md", "README.zh-CN.md"):
        if (ROOT / "SOURCE_MANIFEST.sha256").is_file():
            name = "SOURCE-" + name
        lines = (ROOT / name).read_text(encoding="utf8").splitlines()
        start = next(i for i, line in enumerate(lines) if line.startswith("|") and "MAPE" in line)
        for offset, (mode, expected) in enumerate(metrics.items(), start=2):
            cells = [c.strip() for c in lines[start + offset].replace("**", "").strip("|").split("|")]
            check(cells[1:] == expected, f"{name} disagrees with measurements for {mode}")
            if mode != "full":
                flag = "--theorem off" if mode == "off" else mode
                check(f"`{flag}`" in cells[0], f"{name} missing configuration {flag}")


def audit():
    rows = read("selections")
    runs = read("runs")
    matched = read("predictions")
    targets = {(name, period) for name in DESIGNS for period in PERIODS}
    check(len(rows) == len(targets) and
          {(r["design"], int(r["target_ns"])) for r in rows} == targets, "target grid")
    check(len(runs) == len(DESIGNS) * len(MODES) and
          {(r["design"], r["configuration"]) for r in runs} ==
          {(d, m) for d in DESIGNS for m in MODES}, "project grid")
    check(len(matched) == len({r["id"] for r in matched}) == 61, "prediction sample")
    for r in matched:
        check((r["design"], int(r["target_ns"])) in targets and
              set(r["mapped_by"].split("+")) <= set(MODES[:-1]), "mapping source")
    for r in rows:
        check(int(r["source_ns"]) in PERIODS, "source period")
        if r["changed"] == "0":
            check(r["target_ns"] == r["source_ns"] and all(
                r[k] == r["reselected_" + k] for k in ("area", "tt_ns", "worst_ns", "closed")
            ), "unchanged selection")
    fronts = {}
    for design in sorted(DESIGNS):
        points = [r for r in rows if r["design"] == design]
        fronts[design] = (frontier(points, ""), frontier(points, "reselected_"))
    totals = [sum(len(f[i]) for f in fronts.values()) for i in (0, 1)]
    closure = [sum(int(r[k]) for r in rows) for k in ("closed", "reselected_closed")]
    changes = sum(int(r["changed"]) for r in rows)
    print("TT points", totals, "multi-corner closure", closure, "reselected", changes)
    check((totals, closure, changes) == ([14, 13], [35, 36], 6), "selection totals")
    print("configuration   area MAPE    delay MAPE    mappings    CPU seconds")
    metrics = {}
    for mode in MODES:
        group = [r for r in runs if r["configuration"] == mode]
        check(all(int(r["decisions"]) == 48 * len(PERIODS) and
                  int(r["identical_to_full"]) == len(PERIODS) for r in group), mode)
        check(sum(int(r["closed"]) for r in group) == closure[0], mode + " closure")
        costs = sum(float(r["cpu_s"]) for r in group)
        count = sum(int(r["supplemental"]) for r in group)
        if mode == "full":
            check(sum(int(r["dominated"]) for r in group) == 33 and
                  sum(int(r["supplemental_wins"]) for r in group) == 0, "mapping outcomes")
        errors = []
        for metric in ("area", "worst_ns"):
            if mode == "off":
                errors.append("—")
            else:
                error = mean(abs(float(r[mode + "_" + metric]) /
                                 float(r["measured_" + metric]) - 1) for r in matched)
                errors.append(f"{error:.2%}")
        metrics[mode] = errors + [str(count), f"{costs:,.2f}"]
        print(f"{mode:12} {errors[0]:>10} {errors[1]:>13} {count:11} {costs:14,.2f}")
    check_tables(metrics)
    return fronts


def render(fronts, zh):
    def tr(en, cn):
        return cn if zh else en

    title = tr("Area–delay frontiers", "面积与延迟帕累托前沿")
    ink, muted, grid = "#153352", "#465e76", "#dbe4ef"
    first, second, both = "#bf5713", "#007b71", "#274f92"
    items = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1160 740" width="1160" '
        'height="740" role="img" aria-labelledby="title">',
        f'<title id="title">LeanSynth 1.8.0 · {title} · SKY130 HD · TT</title>',
        '<rect width="1160" height="740" rx="12" fill="#f9fbfe"/>',
        """<g font-family="Arial, 'Microsoft YaHei', 'Noto Sans CJK SC', sans-serif">""",
    ]

    def label(x, y, value, size=16, color=muted, bold=False, anchor="start"):
        weight = 700 if bold else 400
        items.append(f'<text x="{x:g}" y="{y:g}" fill="{color}" text-anchor="{anchor}" '
                     f'font-size="{size}" font-weight="{weight}">{escape(str(value))}</text>')

    def line(x1, y1, x2, y2, color=grid):
        items.append(f'<path d="M{x1:g} {y1:g}L{x2:g} {y2:g}" stroke="{color}" />')

    def marker(x, y, color):
        if color == both:
            items.append(f'<circle cx="{x:g}" cy="{y:g}" r="6" fill="{both}" stroke="white"/>')
        elif color == first:
            items.append(f'<rect x="{x-5:g}" y="{y-5:g}" width="10" height="10" '
                         f'fill="white" stroke="{first}" stroke-width="3"/>')
        else:
            items.append(f'<path d="M{x:g} {y-8:g}l8 8 -8 8 -8 -8Z" fill="{second}" stroke="white"/>')

    label(30, 40, title, 26, ink, True)
    label(1130, 39, "LeanSynth 1.8.0   /   SKY130 HD   /   OpenSTA TT", 18, muted, True, "end")
    for x, key, text in (
        (40, both, tr("Shared point", "两者共有")),
        (235, first, tr("Original only", "仅原始优选")),
        (430, second, tr("Reselected only", "仅跨周期重选")),
    ):
        marker(x, 77, key)
        label(x + 16, 83, text, 17, ink)
    label(1130, 83, tr("X axis · Cell area (µm²)   /   Y axis · TT delay (ns)", "横轴  单元面积 (µm²)   ·   纵轴  典型角延迟 (ns)"),
          17, muted, False, "end")
    line(30, 104, 1130, 104)
    for i, (name, (xs, ys)) in enumerate(AXES.items()):
        left, top = 92 + 570 * (i % 2), 164 + 246 * (i // 2)
        width, height = 449, 147
        label(left - 58, top - 22, name, 21, ink, True)
        suite = tr("XiangShan", "香山") if i < 2 else "EPFL"
        label(left + width, top - 22, suite, 16, muted, False, "end")

        def pos(pt):
            x, y = pt
            check(xs[0] <= x <= xs[-1] and ys[0] <= y <= ys[-1], "axis limits for " + name)
            return (left + width * (x - xs[0]) / (xs[-1] - xs[0]),
                    top + height * (ys[-1] - y) / (ys[-1] - ys[0]))

        for val in xs:
            x, y = pos((val, ys[0]))
            line(x, top, x, y)
            label(x, y + 25, val, anchor="middle")
        for val in ys:
            x, y = pos((xs[0], val))
            line(x, y, left + width, y)
            label(x - 12, y + 6, val, anchor="end")
        before, after = fronts[name]
        shared = set(before).intersection(after)
        for series, color in ((before, first), (after, second)):
            for p, q in zip(series, series[1:]):
                a, b = pos(p)
                c, d = pos(q)
                common = p in shared and q in shared
                if common and color == second:
                    continue
                style = ' stroke-dasharray="6 4"' if color == first and not common else ''
                items.append(f'<path d="M{a:g} {b:g}H{c:g}V{d:g}" fill="none" '
                             f'stroke="{both if common else color}" stroke-width="2.3"{style}/>')
        for point in sorted(set(before).union(after)):
            color = both if point in shared else first if point in before else second
            marker(*pos(point), color)
    line(30, 589, 1130, 589)
    label(32, 627, tr("One shared point at all six targets", "六个目标周期均得到同一个点"), 19, ink, True)
    for i, name in enumerate(SINGLE):
        before, after = fronts[name]
        check(before == after and len(before) == 1, name)
        area, delay = before[0]
        x = 42 + 568 * i
        marker(x, 663, both)
        label(x + 16, 669, name, 18, ink, True)
        label(x + 266, 669, f"{area:.4f} µm²    /    {delay:.4f} ns", 17, ink)
    label(32, 716, tr("Each panel uses its own scale. Steps show the lowest measured delay under an area cap.",
                       "各子图使用独立刻度。阶梯表示在给定面积上限下可达到的最低实测延迟。"), 16)
    return "\n".join(items + ["</g>", "</svg>", ""])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate both figures")
    args = parser.parse_args()
    data = audit()
    for suffix in ("", ".zh-CN"):
        svg = ASSETS / ("rtl" + suffix + ".svg")
        content = render(data, bool(suffix)).encode("utf8")
        if args.write:
            svg.write_bytes(content)
        check(svg.read_bytes() == content, "outdated figure " + svg.name)
