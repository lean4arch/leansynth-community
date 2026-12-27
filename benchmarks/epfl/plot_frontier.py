"""Render the two README figures from the 16 ns reference sweeps (standard library)."""

import argparse
import csv
from pathlib import Path

HERE = Path(__file__).resolve().parent
ASSETS = HERE.parents[1] / "docs" / "assets"
PANELS = (
    ("ctrl", 332, 438, range(340, 421, 20), "#08776c"),
    ("dec", 1145, 1490, range(1170, 1451, 70), "#2856b8"),
)


def read_points():
    with (HERE / "frontier.csv").open(encoding="utf-8", newline="") as source:
        data = [r for r in csv.DictReader(source) if float(r["period_ns"]) == 16]
    result = {}
    for name, low, high, _, _ in PANELS:
        points = sorted((float(r["area_um2"]), float(r["worst_ns"]))
                        for r in data if r["design"] == name)
        if not points or not all(low < x < high and 1.10 < y < 1.75 for x, y in points):
            raise ValueError(f"Check plot bounds or missing rows for {name}")
        if any(x1 >= x2 or y1 <= y2 for (x1, y1), (x2, y2) in zip(points, points[1:])):
            raise ValueError(f"Expected a strictly nondominated set for {name}")
        result[name] = points
    return result


def render(frontiers, zh):
    def lang(en, cn):
        return cn if zh else en

    title = lang("EPFL reference frontiers at 16 ns", "EPFL 16 ns 参考实验前沿")
    description = lang(
        "Dots are measured netlists. Each step gives the lowest observed worst-corner delay under an area cap.",
        "圆点代表实测网表。阶梯线表示面积上限内实测可达的最短延迟，延迟取三个工艺角中的最大值。",
    )
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1120" height="486" viewBox="0 0 1120 486" role="img" aria-labelledby="title desc">',
        f'  <title id="title">{title}</title>',
        f'  <desc id="desc">{description}</desc>',
        '  <rect x="1" y="1" width="1118" height="484" rx="14" fill="#fbfdff" stroke="#cbd8e5" stroke-width="2"/>',
        '  <path d="M560 28V458" stroke="#d7e1ed" stroke-width="1.5"/>',
        """  <g font-family="Arial, Helvetica, 'Microsoft YaHei', 'PingFang SC', 'Noto Sans CJK SC', sans-serif">""",
    ]

    def text(x, y, value, size=18, anchor="middle", weight=400, color="#405670"):
        svg.append(f'    <text x="{x:.2f}" y="{y:.2f}" text-anchor="{anchor}" fill="{color}" '
                   f'font-size="{size}" font-weight="{weight}">{value}</text>')

    for index, (name, low, high, ticks, color) in enumerate(PANELS):
        points = frontiers[name]
        dx = index * 550
        left, right = dx + 90, dx + 524
        top, bottom = 110, 344

        def x_coord(area):
            return left + (area - low) / (high - low) * (right - left)

        def y_coord(delay):
            return bottom - (delay - 1.10) / 0.65 * (bottom - top)

        text(dx + 45, 51, name, 31, "start", 700, color)
        text(right, 49, lang(f"16 ns  ·  {len(points)} netlists", f"16 ns  ·  {len(points)} 个网表"), 20, "end")
        text(dx + 45, 87, lang("Worst delay (ns)", "最大延迟 (ns)"), 18, "start", 600)
        for tick in range(11, 18):
            y = y_coord(tick / 10)
            svg.append(f'    <path d="M{left} {y:.2f}H{right}" stroke="#d4e0ec" stroke-width="1.2"/>')
            text(left - 12, y + 6, f"{tick/10:.1f}", 17, "end")
        for tick in ticks:
            x = x_coord(tick)
            svg.append(f'    <path d="M{x:.2f} {top}V{bottom}" stroke="#e3eaf3" stroke-width="1"/>')
            text(x, bottom + 26, f"{tick:,}", 17)
        svg.append(f'    <path d="M{left} {top}V{bottom}H{right}" stroke="#7f98b2" stroke-width="1.6" fill="none"/>')
        text((left + right) / 2, 405, lang("Area cap (µm²)", "面积上限 (µm²)"), 19, weight=600)

        # The best available netlist remains feasible until the next point improves it.
        # Leave the interval below the minimum area blank.
        path = [f"M{x_coord(points[0][0]):.2f} {y_coord(points[0][1]):.2f}"]
        path += [f"H{x_coord(a):.2f}V{y_coord(t):.2f}" for a, t in points[1:]]
        path.append(f"H{right}")
        svg.append(f'    <path d="{"".join(path)}" fill="none" stroke="{color}" stroke-width="2.8"/>')
        for a, t in points:
            svg.append(f'    <circle cx="{x_coord(a):.2f}" cy="{y_coord(t):.2f}" '
                       f'r="4.8" fill="{color}" stroke="white" stroke-width="1.3">'
                       f'<title>{a:.4f} µm² · {t:.6f} ns</title></circle>')
        area_change = 100 * (points[-1][0] / points[0][0] - 1)
        delay_change = 100 * (1 - points[-1][1] / points[0][1])
        summary = lang(f"Area +{area_change:.1f}%     /     Delay −{delay_change:.1f}%",
                       f"面积 +{area_change:.1f}%　 /　 延迟 −{delay_change:.1f}%")
        text(dx + 285, 457, summary, 21, weight=700, color=color)

    svg += ["  </g>", "</svg>"]
    return ("\n".join(svg) + "\n").encode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare without writing")
    args = parser.parse_args()
    points = read_points()
    for zh, filename in [(False, "frontier.svg"), (True, "frontier.zh-CN.svg")]:
        dest = ASSETS / filename
        image = render(points, zh)
        if args.check:
            if dest.read_bytes() != image:
                raise SystemExit(f"Regenerate {filename} from frontier.csv")
        else:
            ASSETS.mkdir(exist_ok=True, parents=True)
            dest.write_bytes(image)
        print(filename, " ".join(f"{name}={len(rows)}" for name, rows in points.items()))


if __name__ == "__main__":
    main()
