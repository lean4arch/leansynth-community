import { prepare, layout } from "./pretext.js";
const $ = (id) => document.getElementById(id);
const all = (s) => [...document.querySelectorAll(s)];
const zh = document.documentElement.lang.startsWith("zh");
const t = (en, cn) => (zh ? cn : en);
const fmt = (n) => n.toLocaleString("en-US");
const path = (f) => new URL(f, import.meta.url);
const inputs = { a: 1, b: 0, ci: 1 };
function drawLogic() {
  const { a, b, ci } = inputs,
    p = a ^ b,
    g = a & b,
    sum = p ^ ci,
    co = g | (p & ci);
  const values = { ...inputs, p, g, t: p & ci, sum, co };
  all("[data-s]").forEach((el) => {
    el.classList.toggle("on", !!values[el.dataset.s]);
    if (el.closest(".pins")) el.nextElementSibling.textContent = values[el.dataset.s];
  });
  all("[data-pin]").forEach((el) => el.setAttribute("aria-pressed", String(!!values[el.dataset.pin])));
  $("equation").textContent = `${a} + ${b} + ${ci} = ${co}${sum}₂`;
}
for (const el of all("[data-pin]")) {
  const toggle = () => {
    inputs[el.dataset.pin] ^= 1;
    drawLogic();
  };
  el.onclick = toggle;
  el.onkeydown = (e) => {
    if (["Enter", " "].includes(e.key)) {
      e.preventDefault();
      toggle();
    }
  };
}
drawLogic();
const dialog = $("movie"),
  video = dialog.querySelector("video");
$("play").onclick = () => {
  dialog.showModal();
  video.play().catch(() => {});
};
dialog.onclose = () => video.pause();
dialog.onclick = (e) => {
  if (e.target === dialog) dialog.close();
};
$("close").onclick = () => dialog.close();
$("language").onclick = (e) => {
  e.currentTarget.hash = location.hash;
};

// Keep the terminal position stable as readers switch between experiment captions.
document.fonts.ready.then(() => {
  const box = $("lab-caption");
  const resize = () => {
    if (!box.clientWidth) return;
    const style = getComputedStyle(box),
      font = style.fontSize + " " + style.fontFamily;
    box.style.minHeight =
      Math.max(
        ...Object.values(descriptions).map(
          (d) => layout(prepare(d[1], font), box.clientWidth, parseFloat(style.lineHeight)).height,
        ),
      ) + "px";
  };
  new ResizeObserver(resize).observe(box);
  resize();
});
const descriptions = {
  adder: [
    t("Eight bits and a carry", "两个 8 位数与一个进位"),
    t(
      "Check the sum and carry of a ripple adder against integer addition for every pair of bytes and both carry inputs.",
      "对每一对 8 位操作数及两种输入进位，逐一比较行波进位加法器和整数加法的结果。",
    ),
  ],
  epfl: [
    t("From RTL to standard cells", "从 RTL 到标准单元"),
    t(
      "Compare seven outputs of the EPFL int2float circuit with its lowered reference for all 2,048 possible inputs.",
      "对 EPFL 的 int2float 电路枚举 2,048 组输入，将七个输出与 RTL 转换的参考网络比较。",
    ),
  ],
  pareto: [
    t("One multiplier, six clock periods", "一个乘法器，六个时钟周期"),
    t(
      "Explore a 6 × 6 unsigned multiplier from 6 to 16 ns. Compare the selected 12-bit product with integer multiplication.",
      "用 6 至 16 ns 的六种周期探索 6 × 6 位无符号乘法器，验证选中方案的 12 位乘积。",
    ),
  ],
};
let kind = "adder",
  ready = false,
  samples = {},
  serial = 0;
function select(k) {
  kind = k;
  serial++;
  const d = samples[k];
  all("[data-kind]").forEach((b) => b.setAttribute("aria-pressed", String(b.dataset.kind === k)));
  $("lab-title").textContent = descriptions[k][0];
  $("lab-caption").textContent = descriptions[k][1];
  $("cmd").textContent = "./demo " + k;
  $("record").href = path(k + ".json");
  $("area").textContent = d.area.toFixed(2);
  $("delay").textContent = d.worst.toFixed(3);
  $("period").textContent = d.selected;
  $("verdict").textContent = "";
  $("verdict").className = "";
  $("verify").disabled = false;
  $("verify").textContent = t(
    "Check " + fmt(d.vectors) + " inputs →",
    "复核 " + fmt(d.vectors) + " 组输入 →",
  );
}
for (const btn of all("[data-kind]"))
  btn.onclick = () => {
    if (ready) {
      select(btn.dataset.kind);
      $("design").value = kind;
      change();
    }
  };
$("copy").onclick = async () => {
  try {
    await navigator.clipboard.writeText($("cmd").textContent);
    $("copy").textContent = t("Copied", "已复制");
  } catch {
    const r = document.createRange();
    r.selectNodeContents($("cmd"));
    getSelection().removeAllRanges();
    getSelection().addRange(r);
    $("copy").textContent = t("Selected", "已选中");
  }
  setTimeout(() => ($("copy").textContent = t("Copy", "复制")), 1600);
};
async function verify(k, d) {
  // Each gate stores its truth table as hexadecimal, followed by topological fanin indices.
  const gates = d.gates.map(([h, ...pins]) => {
    const table = BigInt("0x" + h);
    return [Array.from({ length: 2 ** pins.length }, (_, i) => Number((table >> BigInt(i)) & 1n)), pins];
  });
  const start = d.inputs + 2,
    v = new Uint8Array(start + gates.length);
  const packed = new Uint8Array((d.outputs.length * d.vectors) / 8);
  v[1] = 1;
  for (let n = 0; n < d.vectors; n++) {
    for (let i = 0; i < d.inputs; i++) v[i + 2] = (n >> i) & 1;
    let j = start;
    for (const [table, pins] of gates) {
      let row = 0;
      for (let i = 0; i < pins.length; i++) row |= v[pins[i]] << i;
      v[j++] = table[row];
    }
    let value = 0;
    for (let i = 0; i < d.outputs.length; i++) {
      const bit = v[d.outputs[i]];
      value |= bit << i;
      packed[(i * d.vectors + n) >> 3] |= bit << (n & 7);
    }
    if (k === "adder" && value !== (n & 255) + ((n >> 8) & 255) + (n >> 16)) return false;
    if (k === "pareto" && value !== (n & 63) * (n >> 6)) return false;
  }
  const digest = await crypto.subtle.digest("SHA-256", packed);
  return [...new Uint8Array(digest)].map((v) => v.toString(16).padStart(2, "0")).join("") === d.truth;
}
$("verify").onclick = async () => {
  if (!ready) return;
  const id = ++serial,
    k = kind,
    d = samples[k];
  $("verify").disabled = true;
  $("verdict").className = "";
  $("verdict").textContent = t("Checking the mapped functions…", "正在计算映射函数…");
  await new Promise((r) => requestAnimationFrame(() => requestAnimationFrame(r)));
  try {
    const ok = await verify(k, d);
    if (id !== serial) return;
    $("verdict").textContent = ok
      ? t("✓ All " + fmt(d.vectors) + " assignments agree.", "✓ 全部 " + fmt(d.vectors) + " 组输入吻合。")
      : t("Output mismatch.", "输出不匹配。");
    $("verdict").className = ok ? "pass" : "error";
  } catch {
    if (id === serial) {
      $("verdict").textContent = t(
        "Check unavailable. Use HTTPS or the local runner.",
        "复核不可用，请使用 HTTPS 或本地脚本。",
      );
      $("verdict").className = "error";
    }
  } finally {
    if (id === serial) $("verify").disabled = false;
  }
};

let zoomed = true;
$("zoom").onclick = () => {
  zoomed = !zoomed;
  drawPlot();
};
let period = 0,
  points = [],
  front = [],
  pick = null;
const design = $("design");
function filter() {
  const data = samples[design.value];
  points = data.points.filter((p) => !period || p[0] === period);
  front = [];
  for (const p of [...points].sort((a, b) => a[1] - b[1] || a[2] - b[2] || a[0] - b[0])) {
    if (p[4] >= 0 && p[5] === 0 && (!front.length || p[2] < front.at(-1)[2])) front.push(p);
  }
  pick =
    front.find((p) => p[1] === data.area && p[2] === data.worst) ||
    front[Math.floor(front.length * 0.36)] ||
    points[0];
  all("#filters button").forEach((b) => b.setAttribute("aria-pressed", String(+b.dataset.p === period)));
  $("counts").textContent = t(
    points.length + " measurements · " + front.length + " frontier points",
    points.length + " 组测量记录 · " + front.length + " 个前沿点",
  );
  const csv =
    [
      "period_ns,area_um2,worst_ns,setup_slack_ns,hold_slack_ns,electrical_violations",
      ...points.map((p) => p.join(",")),
    ].join("\n") + "\n";
  const link = $("export");
  if (link.href.startsWith("blob:")) URL.revokeObjectURL(link.href);
  link.href = URL.createObjectURL(new Blob([csv], { type: "text/csv" }));
  link.download = design.value + "-" + (period || "all") + ".csv";
  drawPlot();
}
function change() {
  period = 0;
  $("filters").replaceChildren();
  for (const p of [0, ...samples[design.value].periods]) {
    const b = document.createElement("button");
    b.dataset.p = p;
    b.textContent = p ? p + " ns" : t("All periods", "全部周期");
    b.onclick = () => {
      period = p;
      filter();
    };
    $("filters").append(b);
  }
  filter();
}
function move(step) {
  if (!front.length) return;
  let pos = front.indexOf(pick);
  pick = front[pos < 0 ? 0 : (pos + step + front.length) % front.length];
  drawPlot();
}
$("prev").onclick = () => move(-1);
$("next").onclick = () => move(1);
design.onchange = () => {
  if (ready) change();
};
function drawPlot() {
  if (!points.length) return;
  const graph = $("graph"),
    w = Math.max(graph.clientWidth, 250),
    small = w < 500,
    h = small ? 271 : 354;
  const x0 = small ? 57 : 64,
    y0 = 20,
    ww = w - x0 - 23,
    hh = h - y0 - 52;
  $("zoom").setAttribute("aria-pressed", String(zoomed));
  $("zoom").textContent = zoomed ? t("Show all points", "全部点") : t("Zoom to frontier", "放大前沿");
  const domain = (i) => {
    const s = (zoomed && front.length > 1 ? front : points).map((p) => p[i]);
    let a = Math.min(...s),
      b = Math.max(...s),
      m = Math.max(0.00001, (b - a) * 0.055);
    return [Math.max(0, a - m), b + m];
  };
  const [lo, hi] = domain(1),
    [bot, top] = domain(2);
  const x = (p) => x0 + ((p[1] - lo) * ww) / (hi - lo),
    y = (p) => y0 + ((top - p[2]) * hh) / (top - bot);
  const visible = points.filter((p) => p[1] >= lo && p[1] <= hi && p[2] >= bot && p[2] <= top);
  const grid = [],
    ticks = small ? 3 : 5;
  for (let i = 0; i <= ticks; i++) {
    const X = x0 + (ww * i) / ticks,
      Y = y0 + (hh * i) / ticks;
    grid.push(`<path stroke="#dfe9eb" d="M${X} ${y0}v${hh} M${x0} ${Y}h${ww}"/>`);
    grid.push(
      '<text x="' + X + '" y="' + (h - 31) + '">' + (lo + ((hi - lo) * i) / ticks).toFixed(0) + "</text>",
    );
    grid.push(
      '<text x="' +
        (x0 - 10) +
        '" y="' +
        (Y + 4) +
        '" text-anchor="end">' +
        (top - ((top - bot) * i) / ticks).toFixed(1) +
        "</text>",
    );
  }
  const dot = (p, r, color) =>
    '<circle cx="' + x(p) + '" cy="' + y(p) + '" r="' + r + '" fill="' + color + '"/>';
  if (!visible.includes(pick)) pick = front[0];
  const label = t("Area", "面积") + " (µm²)",
    delay = t("Worst delay", "最坏角延迟") + " (ns)";
  graph.innerHTML =
    '<svg viewBox="0 0 ' +
    w +
    " " +
    h +
    '" role="img" aria-label="' +
    label +
    " / " +
    delay +
    '"><g text-anchor="middle">' +
    grid.join("") +
    '<text x="' +
    (x0 + ww / 2) +
    '" y="' +
    (h - 4) +
    '">' +
    label +
    '</text><text transform="translate(12 ' +
    (y0 + hh / 2) +
    ') rotate(-90)">' +
    delay +
    "</text></g>" +
    visible.map((p) => dot(p, small ? 1.8 : 2.35, "#a0b4c390")).join("") +
    '<polyline fill="none" stroke="#087a70" stroke-width="2" points="' +
    front.map((p) => x(p) + "," + y(p)).join(" ") +
    '"/>' +
    front.map((p) => dot(p, small ? 2.6 : 3.65, "#087a70")).join("") +
    dot(pick, 8, "#122e47") +
    dot(pick, 6, "#fff") +
    dot(pick, 4, "#de782f") +
    "</svg>";
  graph.querySelector("svg").onclick = (e) => {
    const r = e.currentTarget.getBoundingClientRect(),
      X = ((e.clientX - r.left) * w) / r.width,
      Y = ((e.clientY - r.top) * h) / r.height;
    const dist = (p) => (x(p) - X) ** 2 + (y(p) - Y) ** 2;
    pick = visible.reduce((a, p) => (dist(p) < dist(a) ? p : a));
    drawPlot();
  };
  const [clock, area, worst, slack, hold, drc] = pick,
    idx = front.indexOf(pick);
  $("ranker").textContent =
    idx === -1 ? t("Candidate", "候选方案") : t("Frontier ", "前沿 ") + (idx + 1) + " / " + front.length;
  $("cursor").innerHTML = [
    [t("Target", "目标周期"), clock + " ns"],
    [t("Area", "面积"), area.toFixed(2) + " µm²"],
    [t("Worst delay", "最坏角延迟"), worst.toFixed(3) + " ns"],
    [t("Setup slack", "建立裕量"), slack.toFixed(3) + " ns"],
    [t("Hold slack", "保持裕量"), hold.toFixed(3) + " ns"],
    [t("Electrical violations", "电气违规"), drc],
  ]
    .map(([a, b]) => "<div><dt>" + a + "</dt><dd>" + b + "</dd></div>")
    .join("");
  $("prev").disabled = $("next").disabled = !front.length;
}
new ResizeObserver(drawPlot).observe($("graph"));
Promise.all(
  Object.keys(descriptions).map(async (k) => {
    const res = await fetch(path(k + ".json"));
    if (!res.ok) throw Error(k);
    samples[k] = await res.json();
  }),
)
  .then(() => {
    ready = true;
    const target = location.hash.slice(1);
    const initial = Object.hasOwn(descriptions, target) ? target : "adder";
    select(initial);
    change();
    if (initial === target) $("experiments").scrollIntoView({ behavior: "instant" });
    if (target === "demo") $("play").click();
  })
  .catch(() => {
    $("verdict").textContent = t(
      "The measurements could not load. Reload this page.",
      "未能加载测量数据，请刷新页面。",
    );
    $("verify").disabled = true;
  });
