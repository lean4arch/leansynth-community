"use strict";
(() => {
  const $ = (id) => document.getElementById(id);
  const original = JSON.parse($("data").textContent);
  const local = original === null;
  let zh = navigator.language?.startsWith("zh"),
    data = original,
    output = ".",
    view = 0,
    pick = 0;
  let token = "",
    poll,
    loaded,
    selectedAction = 0;
  const staticText = new Map();
  const tr = (en, cn) => (zh ? cn : en);
  const diction = {
    "Open run": "打开结果",
    "New run": "新建任务",
    Workspace: "工作区",
    "Open a run": "打开综合结果",
    "Enter a completed output directory in this workspace. Use": "输入工作区中的综合结果目录。可用",
    "for the workspace itself.": "表示当前工作区。",
    "Output directory": "输出目录",
    "New synthesis run": "新建综合任务",
    "Use trusted files inside the workspace. Synthesis uses the bundled block constraints.":
      "请填写工作区内可信文件的相对路径。综合采用内置模块约束。",
    "Technology library": "工艺库",
    "Bundled SKY130 HD": "内置 SKY130 HD",
    "Technology file (.toml)": "工艺配置文件 (.toml)",
    "Technology file": "工艺配置文件",
    "Liberty files": "Liberty 文件",
    "Named corners": "自定义工艺角",
    "Library paths are relative to the TOML file.": "配置中的库路径相对于 TOML 文件所在目录。",
    "Enter one file per line. Each file defines one corner.": "每行输入一个文件，每个文件对应一个工艺角。",
    "Enter one NAME=path per line. Repeat a name to combine files for that corner.":
      "每行输入一组 名称=路径。同一工艺角的多个库文件使用相同名称。",
    "Input file": "输入文件",
    "NAND text, Verilog, SystemVerilog or hardware JSON": "NAND 文本、Verilog、SystemVerilog 或 JSON 硬件描述",
    "Macro files (optional)": "宏库文件（可选）",
    "Use one .lib, .lib.gz or .json path per line.": "每行输入一个 .lib、.lib.gz 或 .json 文件路径。",
    "Top module": "顶层模块",
    "for RTL": "RTL 输入",
    "New output directory": "新输出目录",
    "Periods (ns)": "周期 (ns)",
    "Search effort": "搜索模式",
    "Quality": "质量优先",
    "Fast": "快速",
    "Search steps": "搜索步数",
    "Search variant": "搜索配置",
    "Theorem search": "定理驱动搜索",
    Off: "关闭",
    Automatic: "自动",
    Aggressive: "积极搜索",
    "Disable one component": "逐项消融",
    None: "不关闭任何模块",
    "Post-mapping gain prediction": "关闭映射后收益预测",
    "Adaptive decision allocation": "关闭自适应搜索预算分配",
    "Extended word-level RTL rewrites": "关闭扩展的字级 RTL 结构重构",
    "Exact cover costing for shared logic": "关闭共享逻辑的精确覆盖计价",
    "Calibration by structure class": "关闭按结构类别校准",
    "Extra nondominated candidates across periods": "关闭跨周期额外非支配候选",
    "Rule compiler": "关闭规则编译",
    "E-graph": "关闭等价图",
    "Multi-objective extraction": "关闭多目标提取",
    "Theorem competition": "关闭定理候选竞争",
    "Learned rule ranking": "关闭学习排序",
    "Proof and counterexample reuse": "关闭证明与反例复用",
    "theorem search requires Liberty views and --effort quality": "定理驱动搜索需要 Liberty 工艺库和质量优先模式。",
    "Full search": "完整搜索",
    "Skip critical-path rewrites": "关闭关键路径重构",
    "Skip sharing rewrites": "关闭共享逻辑重构",
    "Skip area recovery": "关闭面积回收",
    "Disable adaptive competition": "关闭自适应竞争",
    "Skip critical rewrites and competition": "同时关闭关键路径重构与自适应竞争",
    "Choose explicit Liberty views or a design with state for this variant.":
      "此配置需要显式指定 Liberty 工艺库，或使用含状态的设计。",
    Objective: "优化目标",
    Balanced: "均衡",
    Area: "面积",
    Threads: "线程数",
    "Check equivalence": "等价验证",
    Delay: "延迟",
    "Run synthesis": "开始综合",
    "Logic synthesis": "逻辑综合",
  };
  const walker = document.createTreeWalker(document.body, NodeFilter.SHOW_TEXT);
  while (walker.nextNode()) {
    const text = walker.currentNode;
    if (Object.hasOwn(diction, text.data.trim())) staticText.set(text, text.data);
  }
  const icons = {
    overview: "M3 3h7v7H3z M14 3h7v7h-7z M3 14h7v7H3z M14 14h7v7h-7z",
    design: "M12 3l9 5-9 5-9-5z M3 12l9 5 9-5 M3 16l9 5 9-5",
    pareto: "M3 3v18h18 M6 6l3 5 5 4 6 2 M5 6h2 M8 11h2 M13 15h2 M19 17h2",
    timing: "M12 3a9 9 0 1 0 .001 0M12 7v5l4 2",
    search: "M2 12h5l3-8 4 16 3-8h5",
    check: "M4 5l8-3 8 3v6q0 7-8 11-8-4-8-11z M8 11l3 3 5-5",
    download: "M3 16v5h18v-5 M12 3v12m-5-5 5 5 5-5",
    area: "M4 4h16v16H4z M8 16l8-8m-7 0h7v7",
    hold: "M4 6h16M4 18h16M8 10v4M16 10v4",
    setup: "M3 6h7l4 12h7M3 18h4l2-5m6-2 2-5h4",
    arrow: "M4 12h16m-6-6 6 6-6 6",
    warn: "M12 3a9 9 0 1 0 .001 0M12 8v5m0 3v.2",
  };
  const esc = (x) =>
    String(x ?? "—").replace(
      /[&<>"']/g,
      (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" })[c],
    );
  const icon = (name) =>
    `<svg class="icon" aria-hidden="true" viewBox="0 0 24 24"><path d="${icons[name]}"/></svg>`;
  const numeric = (x) => x !== "" && x != null && Number.isFinite(+x);
  const n = (x, digits = 4) =>
    numeric(x)
      ? (+x).toLocaleString("en-US", {
          maximumFractionDigits: digits,
          ...(Math.abs(x) > 0 && Math.abs(x) < 10 ** -digits ? { notation: "scientific" } : {}),
        })
      : "—";
  const fmt = (x, unit) => `${n(x)} ${unit}`;
  const badge = (msg, ok) =>
    `<span class="badge ${ok == null ? "neutral" : ok ? "" : "warn"}">${ok == null ? "" : icon(ok ? "check" : "warn")}${esc(msg)}</span>`;
  const route = (v, msg) =>
    `<button type="button" class="link" data-view="${v}">${msg}${icon("arrow")}</button>`;
  const table = (headers, rows) =>
    `<div class="scroll"><table><thead><tr>${headers.map((h) => `<th scope="col">${h}</th>`).join("")}</tr></thead><tbody>${rows.join("")}</tbody></table></div>`;
  const row = (items, attrs = "") =>
    `<tr ${attrs}>${items.map((f) => `<td>${f}</td>`).join("")}</tr>`;
  const kv = (rows) =>
    `<dl class="kv">${rows.map(([label, value]) => `<dt>${label}</dt><dd>${value}</dd>`).join("")}</dl>`;
  const title = (label, sub = "", actions = "") =>
    `<div class="head title"><div><div class="label">${esc(data.summary.top || "LeanSynth")}</div><h1>${label}</h1><p>${sub}</p></div><div class="actions">${actions}</div></div>`;
  const card = (label, body, action = "") =>
    `<section class="card"><div class="head"><h2>${label}</h2>${action}</div>${body}</section>`;
  const stat = (iconName, label, value, unit = "", style = "") =>
    `<div class="card stat"><h3>${icon(iconName)}${label}</h3><div class="value ${style}">${value}<small>${unit}</small></div></div>`;
  const slack = (x) => (!numeric(x) ? "" : x >= 0 ? "good" : "bad");
  const area = () => tr("Cell area", "单元面积");
  const areaUnit = (custom = data?.summary?.technology_sha256) =>
    custom ? tr("lib. units", "库单位") : "µm²";
  const areaCap = (custom) => tr("Area cap", "面积上限") + " (" + areaUnit(custom) + ")";
  const worst = () => tr("Worst delay", "最大延迟");
  const setup = () => tr("Setup slack", "建立裕量");
  const hold = () => tr("Hold slack", "保持裕量");
  const period = () => tr("Period", "周期");
  const candidate = () => tr("Candidate", "候选");
  const idShort = (p) => esc(p.candidate?.slice(0, 12));
  const frontier = () => tr("Pareto frontier", "帕累托前沿");
  const checks = () => tr("Electrical violations", "电气违规数");
  const netButton = (id = null) => {
    const label =
      icon("download") + (id === null ? tr("Mapped netlist", "映射网表") : tr("Netlist", "网表"));
    if (local) return `<button class="primary" data-net="${esc(id ?? "")}">${label}</button>`;
    const blob = data.netlists?.[id || "mapped"];
    if (blob)
      return `<a download="${esc(id || "mapped")}.v" class="button primary" href="data:application/octet-stream;base64,${esc(blob)}">${label}</a>`;
    const path =
      id === null ? "netlist/mapped.v" : "pareto/candidates/" + encodeURIComponent(id) + ".v";
    return `<a download class="button primary" href="../${path}">${label}</a>`;
  };
  const csvButton = () =>
    `<button data-csv>${icon("download")}${tr("Export CSV", "导出 CSV")}</button>`;
  const cornerName = (k) =>
    esc(["ss", "tt", "ff"].includes(k) && data.summary.technology === "sky130hd" ? k.toUpperCase() : k);
  const cornerLabel = (k) => {
    const label = data.summary.technology === "sky130hd" && new Map([
      ["ss", tr("Slow", "慢速")], ["tt", tr("Typical", "典型")], ["ff", tr("Fast", "快速")],
    ]).get(k);
    return cornerName(k) + (label ? " · " + label : "");
  };
  function corners() {
    const t = data.timing,
      rows = t.corners || [];
    const max = Math.max(0.000001, ...rows.map((c) => +c.delay_ns));
    if (!rows.length)
      return `<p class="empty">${tr("Corner data unavailable.", "暂无工艺角数据。")}</p>`;
    return `<div class="bars">${rows.map((c) => `<div><div class="head"><b>${cornerLabel(c.corner)}</b><span>${fmt(c.delay_ns, "ns")}</span></div><div class="track"><div class="fill" style="width:${Math.max(0, (c.delay_ns / max) * 100)}%;background:${c.corner === t.critical_corner ? "#2856d8" : "#88a9fb"}"></div></div></div>`).join("")}</div>
    <div class="section"><div class="head"><span class="muted">${checks()}</span><b>${n(data.summary.electrical_violations)}</b></div></div>`;
  }
  function scatter(full) {
    const labels = [
      [tr("Evaluated", "已评估"), "#aabbcf"],
      [frontier(), "#2856d8"],
      [tr("Mapped", "已映射"), "#068772"],
    ];
    const legend = `<div class="legend">${labels.map(([t, c]) => `<span><i class="dot" style="color:${c}"></i>${t}</span>`).join("")}</div>`;
    return card(
      tr("Area vs. delay", "面积与延迟"),
      legend + `<div id="plot" data-full="${full}"></div><div id="readout" class="readout"></div>`,
      full ? csvButton() : route(2, tr("Explore", "查看前沿")),
    );
  }
  function draw() {
    const plot = $("plot");
    if (!plot) return;
    const full = plot.dataset.full === "true";
    const f = data.front,
      s = data.summary,
      mapped = { area: s.area_um2, worst: s.worst_ns };
    const pts = [...f, ...data.points, mapped].filter((p) => numeric(p.area) && numeric(p.worst));
    if (!pts.length) return;
    const w = Math.max(plot.clientWidth, 250),
      h = full ? 340 : 265;
    const xs = pts.map((p) => +p.area),
      ys = pts.map((p) => +p.worst);
    function limits(arr) {
      const a = Math.min(...arr),
        b = Math.max(...arr),
        pad = (b - a || Math.abs(a) || 1) * 0.09;
      return [Math.max(0, a - pad), b + pad];
    }
    const [xmin, xmax] = limits(xs),
      [ymin, ymax] = limits(ys);
    const left = w < 380 ? 56 : 80,
      right = w - 34,
      base = h - 46,
      top = 30;
    const x = (p) => left + ((p.area - xmin) / (xmax - xmin)) * (right - left);
    const y = (p) => base - ((p.worst - ymin) / (ymax - ymin)) * (base - top);
    const scale = (a, b, v) => n(v, Math.max(0, Math.min(8, Math.ceil(Math.log10(10 / (b - a))))));
    const tip = (p) => `${fmt(p.area, areaUnit())} · ${fmt(p.worst, "ns")}`;
    let svg = `<svg class="plot" viewBox="0 0 ${w} ${h}" aria-label="${frontier()}"><text x="${left}" y="12">${worst()} (ns)</text>`;
    for (let i = 0; i <= 4; i++) {
      const yy = base - ((base - top) * i) / 4;
      svg += `<path stroke="#e2e8f2" d="M${left} ${yy}H${right}"/><text text-anchor="end" x="${left - 9}" y="${yy + 4}">${scale(ymin, ymax, ymin + ((ymax - ymin) * i) / 4)}</text>`;
    }
    const count = Math.max(1, Math.min(6, Math.floor((right - left) / 85)));
    for (let i = 0; i <= count; i++)
      svg += `<text text-anchor="middle" x="${left + ((right - left) * i) / count}" y="${base + 18}">${scale(xmin, xmax, xmin + ((xmax - xmin) * i) / count)}</text>`;
    svg += `<text text-anchor="middle" x="${(left + right) / 2}" y="${h - 4}">${area()} (${areaUnit()})</text>`;
    for (const p of data.points)
      if (numeric(p.area) && numeric(p.worst))
        svg += `<circle r="3" cx="${x(p)}" cy="${y(p)}" fill="#afbed3" opacity=".65"><title>${tip(p)}</title></circle>`;
    const line = [...f]
      .sort((a, b) => a.area - b.area)
      .map((p) => x(p) + "," + y(p))
      .join(" ");
    if (line) svg += `<polyline points="${line}" stroke="#2856d8" stroke-width="2" fill="none"/>`;
    for (const [i, p] of f.entries())
      svg += `<g role="button" tabindex="0" data-pick="${i}" aria-label="${esc(p.candidate)}, ${tip(p)}" transform="translate(${x(p)} ${y(p)})"><title>${esc(p.candidate)} · ${tip(p)}</title><circle r="11" fill="transparent"/><circle r="5" stroke="#fff" stroke-width="1.5" fill="#2856d8"/></g>`;
    if (numeric(mapped.area) && numeric(mapped.worst))
      svg += `<circle r="8.5" cx="${x(mapped)}" cy="${y(mapped)}" fill="none" stroke="#068772" stroke-width="3" pointer-events="none"/>`;
    const target = f[pick];
    if (target)
      svg += `<circle r="13" cx="${x(target)}" cy="${y(target)}" stroke="#2856d8" stroke-dasharray="3 3" fill="none" pointer-events="none"/>`;
    plot.innerHTML = svg + "</svg>";
    $("readout").innerHTML = target
      ? `<b class="id" title="${esc(target.candidate)}">${idShort(target)}</b><span>${tip(target)}</span>${netButton(target.candidate)}`
      : tr("No eligible frontier points", "暂无合格前沿点");
  }
  function candidateTable() {
    const headers = [
      candidate(),
      tr("Transform", "变换"),
      period() + " (ns)",
      area() + " (" + areaUnit() + ")",
      worst() + " (ns)",
      setup() + " (ns)",
      hold() + " (ns)",
    ];
    const rows = data.front.map((p, i) =>
      row(
        [
          `<button class="link" title="${esc(p.candidate)}">${idShort(p)}</button>`,
          esc(p.mode),
          n(p.period),
          n(p.area),
          n(p.worst, 6),
          n(p.slack, 6),
          n(p.hold, 6),
        ],
        `data-pick="${i}" class="${i === pick ? "active" : ""}"`,
      ),
    );
    return card(
      frontier() + " · " + rows.length,
      rows.length
        ? table(headers, rows)
        : `<p class="empty">${tr("No eligible frontier points", "暂无合格前沿点")}</p>`,
      csvButton(),
    );
  }
  function stateReport(s) {
    const state = s.state_summary;
    if (!state) return "";
    const scope = s.timing_scope || data.timing.timing_scope || "combinational boundaries only";
    const label = scope === "combinational boundaries only"
      ? tr(scope, "仅分析组合逻辑边界间的路径")
      : esc(scope);
    const notice = `<p class="scope">${icon("timing")}<b>${tr("Timing scope", "时序范围")}</b> ${label}</p>`;
    if (view > 1) return notice;
    const stats = [
      [tr("Registers", "寄存器数"), n(state.registers)],
      [tr("Memories", "存储器数"), n(state.memories)],
      [tr("Macro instances", "宏实例数"), n(state.macro_instances)],
      [tr("State area", "时序单元面积"), fmt(state.state_area, areaUnit())],
      [tr("Macro area", "宏面积"), fmt(state.macro_area, areaUnit())],
    ];
    return notice + `<dl class="state-summary">${stats.map(([key, value]) => `<div><dt>${key}</dt><dd>${value}</dd></div>`).join("")}</dl>`;
  }
  function constraintStatus(s) {
    if (s.state_summary) {
      if (s.timing_applicable === false || s.state_summary.no_combinational_outputs)
        return badge(tr("No active timing endpoints", "无有效时序端点"));
      if (typeof s.boundary_constraints_met !== "boolean")
        return badge(tr("Boundary constraints unavailable", "边界约束结果不可用"));
      const met = s.boundary_constraints_met && s.area_met !== false;
      return badge(met ? tr("Boundary constraints met", "满足边界约束") : tr("Boundary constraints missed", "未满足边界约束"), met);
    }
    const met = s.meets_constraints && s.area_met !== false;
    return badge(met ? tr("Constraints met", "满足约束") : tr("Constraints missed", "未满足约束"), met);
  }
  function overview() {
    const s = data.summary;
    const status = constraintStatus(s);
    const heading = `<div class="head title"><div><div class="label">${tr("Synthesis overview", "综合概览")}</div><h1>${esc(s.top || "LeanSynth")}</h1><p>${esc(s.technology)} · ${fmt(s.period_ns, "ns")} · ${n(s.executed)} ${tr("steps", "步")}</p></div><div class="actions">${s.status === "partial" ? badge(tr("Partial", "部分完成"), false) : ""}${status}${netButton()}</div></div>`;
    if (noTiming()) return heading + areaOnly();
    return heading + `
      <div class="stats">${stat("area", area(), n(s.area_um2), areaUnit())}${stat("timing", worst(), n(s.worst_ns), "ns")}${stat("setup", setup(), n(s.setup_slack_ns), "ns", slack(s.setup_slack_ns))}${stat("hold", hold(), n(s.hold_slack_ns), "ns", slack(s.hold_slack_ns))}</div>
      <div class="grid">${scatter(false)}${card(tr("Delay by corner", "工艺角延迟"), corners(), route(3, tr("Timing", "时序")))}</div>${candidateTable()}`;
  }
  function design() {
    const s = data.summary;
    return (
      title(
        tr("Design", "设计"),
        tr("Selected netlist and run settings", "选定网表和综合参数"),
        netButton(),
      ) +
      `<div class="grid">${card(
        tr("Inputs and constraints", "输入与约束"),
        kv([
          [tr("Top module", "顶层模块"), esc(s.top)],
          [tr("Sources", "源文件"), (s.sources || []).map(esc).join("<br>") || "—"],
          [tr("Technology", "工艺库"), esc(s.technology)],
          [tr("Corners", "工艺角"), (data.timing.corners || []).map((c) => cornerName(c.corner)).join(", ") || "—"],
          [
            tr("Periods (ns)", "周期 (ns)"),
            (s.periods || [s.period_ns]).map((p) => n(p)).join(", "),
          ],
          [areaCap(), n(s.max_area_um2)],
        ]),
      )}${card(
        tr("Search settings", "搜索设置"),
        kv([
          [tr("Objective", "优化目标"), esc(s.objective)],
          [tr("Variant", "策略"), esc(s.variant)],
          ...(s.theorem ? [[tr("Theorem search", "定理驱动搜索"), esc(s.theorem)]] : []),
          ...(s.theorem_disable && s.theorem_disable !== "none"
            ? [[tr("Disabled component", "消融模块"), esc(s.theorem_disable)]] : []),
          [tr("Steps per period", "每周期步数上限"), n(s.budget)],
          [tr("Threads", "线程数"), n(s.threads)],
          [tr("Elapsed", "用时"), fmt(s.elapsed_s, "s")],
        ]),
      )}</div>` +
      card(
        tr("SHA-256 digests", "SHA-256 摘要"),
        kv(
          [
            [tr("Input", "输入"), s.input_sha256],
            ["SDC", s.sdc_sha256],
            ...(s.technology_sha256 ? [[tr("Technology", "工艺库"), s.technology_sha256]] : []),
            [tr("Mapped netlist", "映射网表"), s.output_sha256],
          ].map(([k, v]) => [k, `<code>${esc(v)}</code>`]),
        ),
      )
    );
  }
  const noTiming = () => data.summary.timing_applicable === false ||
    data.timing.timing_applicable === false || data.summary.state_summary?.no_combinational_outputs;
  const noEndpoints = () => tr(
    "No active timing endpoints. Delay and slack are unavailable.",
    "无有效时序端点，无法计算延迟和时序裕量。",
  );
  function areaOnly() {
    const s = data.summary;
    return stat("area", area(), n(s.area_um2), areaUnit()) +
      card(tr("Implementations", "实现方案"), table(
        [candidate(), area() + " (" + areaUnit() + ")", tr("Netlist", "网表")],
        data.front.map((p) => row([idShort(p), n(p.area), netButton(p.candidate)])),
      ), csvButton());
  }
  function pareto() {
    if (noTiming()) return title(tr("Implementations", "实现方案"), noEndpoints()) + areaOnly();
    return (
      title(
        tr("Pareto Explorer", "帕累托探索"),
        tr(
          "Select a point or table row to export its netlist. Lower and left is better.",
          "选择图中点或表格行可导出对应网表。越靠左下角越优。",
        ),
      ) +
      scatter(true) +
      candidateTable()
    );
  }
  function timing() {
    if (noTiming()) return title(tr("Timing", "时序"), noEndpoints());
    const t = data.timing,
      hs = [
        tr("Corner", "工艺角"),
        worst() + " (ns)",
        setup() + " (ns)",
        hold() + " (ns)",
        "Setup TNS (ns)",
        "Hold TNS (ns)",
        tr("Extrapolations", "外推次数"),
      ];
    const cornerRows = (t.corners || []).map((c) =>
      row([
        cornerName(c.corner),
        n(c.delay_ns, 6),
        n(c.setup_slack_ns, 6),
        n(c.hold_slack_ns, 6),
        n(c.setup_tns_ns, 6),
        n(c.hold_tns_ns, 6),
        n(c.extrapolations),
      ]),
    );
    const cells = (path) =>
      path.map((p, i) =>
        row([
          i + 1,
          esc(p.instance),
          esc(p.cell),
          esc(p.output_pin || "—"),
          esc(p.edge),
          n(p.increment_ns, 6),
          n(p.arrival_ns, 6),
          n(p.slew_ns, 6),
          n(p.load_pf, 6),
        ]),
      );
    const pathHeading = [
      tr("Stage", "级数"),
      tr("Instance", "实例"),
      tr("Cell", "单元"),
      tr("Output pin", "输出引脚"),
      tr("Edge", "边沿"),
      tr("Δ (ns)", "增量 (ns)"),
      tr("Arrival (ns)", "到达时间 (ns)"),
      tr("Slew (ns)", "转换时间 (ns)"),
      tr("Load (pF)", "负载 (pF)"),
    ];
    return (
      title(
        tr("Timing", "时序"),
        data.summary.state_summary
          ? tr("Delays exclude register and memory timing checks.", "延迟不含寄存器和存储器的时序检查。")
          : tr("Internal static timing analysis of the mapped netlist", "映射网表的内部静态时序分析"),
      ) +
      card(
        tr("Corner summary", "工艺角汇总"),
        table(hs, cornerRows),
        badge(period() + " " + fmt(data.summary.period_ns, "ns")),
      ) +
      card(
        tr("Critical path", "关键路径") +
          " · " +
          cornerName(t.critical_corner),
        t.critical_path?.length
          ? table(pathHeading, cells(t.critical_path))
          : `<p class="empty">${tr("Run leansynth sta to trace the critical path.", "运行 leansynth sta 追踪关键路径。")}</p>`,
        badge(n(t.critical_path?.length) + " " + tr("stages", "级")),
      ) +
      (t.hold_path?.length
        ? card(
            tr("Hold path", "保持路径") + " · " + cornerName(t.hold_corner),
            table(pathHeading, cells(t.hold_path)),
            badge(n(t.hold_path.length) + " " + tr("stages", "级")),
          )
        : "")
    );
  }
  function search() {
    const rows = data.schedule,
      s = data.summary;
    let page = title(
      tr("AI Search", "AI 搜索"),
      tr("Recorded decisions and measured rewards", "实际执行的搜索决策和奖励"),
    );
    if (!rows.length)
      return (
        page +
        card(
          tr("Action log", "操作记录"),
          `<p class="empty">${tr("No actions recorded.", "没有搜索操作记录。")}</p>`,
        )
      );
    const gained = rows.reduce((sum, r) => sum + (+r.added || 0), 0),
      hasEdits = rows.some((r) => r.operator),
      arms = new Set(rows.map((r) => r.operator || r.arm)).size;
    page += `<div class="stats">${stat("timing", tr("Decisions", "决策次数"), n(rows.length))}${stat("design", tr("Candidates added", "新增候选"), n(gained))}${stat("search", tr("Operators", "算子数"), n(arms))}${stat("area", tr("Prior", "先验"), esc(s.prior))}</div>`;
    const peak = Math.max(1e-9, ...rows.map((r) => Math.abs(+r.reward || 0)));
    const bars = rows.map((r, i) => {
      const reward = +r.reward || 0,
        h = Math.max(3, (Math.abs(reward) / peak) * 90);
      return `<button title="${esc(r.arm)} · ${n(r.reward, 6)}" data-act="${i}" class="${i === selectedAction ? "chosen" : ""}" style="height:${h}%;background:${reward > 0 ? "#2856d8" : reward < 0 ? "#be4b39" : "#b4c2dd"}"></button>`;
    });
    const selected = rows[selectedAction];
    const info = `<div class="readout"><b>#${n(selected.step)} · ${esc(selected.operator || selected.arm)}</b><span>${tr("Reward", "奖励")} ${n(selected.reward, 6)}</span><span>${tr("Added", "新增")} ${n(selected.added)}</span><span>${esc(selected.decision)}</span></div>`;
    const decisions = rows.map((r, i) =>
      row(
        [
          `<button class="link">${n(r.step)}</button>`,
          n(r.period || s.period_ns),
          ...(hasEdits ? [esc(r.attempt), esc(r.operator), n(r.edits), +r.parent_step ? n(r.parent_step) : "—"] : []),
          esc(r.arm),
          n(r.added),
          n(r.reward, 6),
          esc(r.decision),
          ...(!hasEdits ? [esc(r.duel)] : []),
        ],
        `data-act="${i}" class="${i === selectedAction ? "active" : ""}"`,
      ),
    );
    return (
      page +
      card(
        tr("Reward magnitude by decision", "逐步奖励幅度"),
        `<div class="reward">${bars.join("")}</div>${info}`,
      ) +
      card(
        tr("Action log", "操作记录"),
        table(
          [
            tr("Step", "步数"),
            period() + " (ns)",
            ...(hasEdits ? [
              tr("Attempt", "尝试算子"),
              tr("Operator", "执行算子"),
              tr("Edits", "变换数"),
              tr("Parent step", "父步骤"),
              tr("Mapping policy", "映射策略"),
            ] : [tr("Operator", "算子")]),
            tr("Added", "新增"),
            tr("Reward", "奖励"),
            tr("Decision", "决策"),
            ...(!hasEdits ? [tr("Mapper duel", "映射器竞争")] : []),
          ],
          decisions,
        ),
      )
    );
  }
  function verification() {
    const v = data.verification,
      status = v.status || "unverified",
      good = status === "pass",
      fail = status === "fail";
    const label = good
      ? tr("Passed", "通过")
      : fail
        ? tr("Failed", "失败")
        : tr("Unverified", "未验证");
    const msg =
      v.message ||
      tr(
        "Run leansynth verify to check the mapped netlist.",
        "运行 leansynth verify 检查映射网表。",
      );
    const details = kv([
      [tr("Method", "方法"), esc(v.method)],
      [tr("Inputs", "输入数"), n(v.inputs)],
      [tr("Outputs", "输出数"), n(v.outputs)],
      [tr("Vectors", "向量数"), n(v.vectors)],
    ]);
    return (
      title(
        tr("Verification", "验证"),
        tr(
          "Equivalence checks start at the lowered NAND image.",
          "以转换后的 NAND 网表为参考，检查映射网表的功能等价性。",
        ),
      ) +
      card(
        tr("Functional equivalence", "功能等价性"),
        `<p class="section">${esc(msg)}</p>${details}`,
        badge(label, good ? true : fail ? false : null),
      ) +
      (v.counterexample
        ? card(
            tr("Counterexample", "反例"),
            `<pre>${esc(JSON.stringify(v.counterexample, null, 2))}</pre>`,
          )
        : "") +
      card(
        tr("Mapped netlist digest", "映射网表摘要"),
        `<pre>${esc(data.summary.output_sha256)}</pre>`,
        netButton(),
      )
    );
  }
  function display() {
    document.documentElement.lang = zh ? "zh-CN" : "en";
    for (const [node, en] of staticText) node.data = zh ? diction[en.trim()] : en;
    selectTechnology();
    $("lang").textContent = zh ? "EN" : "中文";
    $("mode").textContent = local
      ? tr("Local workspace", "本地工作区")
      : tr("Offline report", "离线报告");
    $("open").hidden = $("create").hidden = !local;
    const labels = [
      tr("Overview", "概览"),
      tr("Design", "设计"),
      tr("Pareto Explorer", "帕累托探索"),
      tr("Timing", "时序"),
      tr("AI Search", "AI 搜索"),
      tr("Verification", "验证"),
    ];
    $("nav").innerHTML = labels
      .map(
        (name, i) =>
          `<button data-view="${i}" aria-current="${i === view && data ? "page" : "false"}" ${data ? "" : "disabled"}>${icon(["overview", "design", "pareto", "timing", "search", "check"][i])}${name}</button>`,
      )
      .join("");
    if (!data) {
      $("content").innerHTML =
        `<section class="card welcome"><div class="label">LeanSynth {{VERSION}}</div><h1>${tr("Synthesis workspace", "逻辑综合工作区")}</h1><p>${tr("Start a local synthesis job or open a completed run to inspect the Pareto frontier, timing paths, search decisions and equivalence checks.", "发起本地综合任务，或打开已有结果，检查帕累托前沿、时序路径、搜索决策和等价验证。")}</p><div class="actions"><button class="primary" data-start>${tr("New run", "新建任务")} ${icon("arrow")}</button><button data-open>${tr("Open run", "打开结果")}</button></div></section>`;
      return;
    }
    const s = data.summary;
    document.title = "LeanSynth • " + (s.top || "{{VERSION}}") + " / " + labels[view];
    $("details").innerHTML =
      `<div class="label">${tr("Current run", "当前任务")}</div>` +
      [
        [period(), fmt(s.period_ns, "ns")],
        [tr("Steps per period", "每周期步数上限"), n(s.budget)],
        [tr("Elapsed", "用时"), fmt(s.elapsed_s, "s")],
      ]
        .map(([k, v]) => `<div class="row"><span class="muted">${k}</span><b>${v}</b></div>`)
        .join("");
    $("content").innerHTML = stateReport(s) + [overview, design, pareto, timing, search, verification][view]();
    draw();
  }
  function save(blob, name) {
    const a = document.createElement("a");
    a.href = URL.createObjectURL(blob);
    a.download = name;
    a.click();
    setTimeout(() => URL.revokeObjectURL(a.href), 30000);
  }
  function csv() {
    const keys = ["candidate", "mode", "period", "area",
      ...(noTiming() ? [] : ["worst", "slack", "hold"]), "drc", "sha256"];
    const cell = (x) => {
      let text = String(x ?? "");
      if (/^\s*[=+\-@]/.test(text) && !numeric(text)) text = "'" + text;
      return '"' + text.replaceAll('"', '""') + '"';
    };
    save(
      new Blob(
        [
          [keys.join(","), ...data.front.map((r) => keys.map((k) => cell(r[k])).join(","))].join(
            "\r\n",
          ),
        ],
        { type: "text/csv" },
      ),
      "frontier.csv",
    );
  }
  function error(message) {
    $("notice").hidden = !message;
    $("notice").textContent = message;
  }
  async function api(path, body = {}) {
    const res = await fetch("/" + path, {
      method: "POST",
      headers: { "Content-Type": "application/json", "X-LeanSynth-Token": token },
      body: JSON.stringify(body),
    });
    if (!res.ok) throw new Error((await res.json()).error || res.statusText);
    return path === "download" ? res.blob() : res.json();
  }
  async function open(run) {
    data = await api("open", { output: run });
    output = run;
    view = 0;
    selectedAction = 0;
    pick = Math.max(
      0,
      data.front.findIndex((p) => p.sha256 === data.summary.output_sha256),
    );
    error("");
    display();
  }
  async function progress() {
    clearTimeout(poll);
    try {
      const job = await api("state");
      $("create").disabled = job.phase === "running";
      if (job.phase === "idle") {
        try {
          await open(".");
        } catch {
          /* A workspace need not be a run. */
        }
        return;
      }
      const box = $("job"),
        expanded = box.querySelector("details")?.open || job.phase === "failed";
      const labels = {
        running: tr("Running", "运行中"),
        failed: tr("Failed", "失败"),
        complete: tr("Complete", "已完成"),
        review: tr("Review checks", "检查结果"),
      };
      box.hidden = false;
      box.innerHTML = `<details ${expanded ? "open" : ""}><summary>${badge(labels[job.phase], job.phase === "running" ? null : job.phase === "complete")} · ${esc(job.output)} · ${tr("Show log", "查看日志")}</summary><pre>${esc(job.log.join("\n"))}</pre></details>`;
      if (job.phase === "running") poll = setTimeout(progress, 1000);
      if (["complete", "review"].includes(job.phase) && loaded !== job.output) {
        await open(job.output);
        loaded = job.output;
      }
    } catch (e) {
      error(e.message);
    }
  }
  function updateVariant() {
    const field = $("variant"),
      variant = field.value,
      restricted = variant === "no_sharing" || variant === "no_recovery",
      native = /(^|\/)(nand\.txt|reference_nand\.v)$/.test($("submit").elements.input.value),
      needsViews = restricted && !$("tech-mode").value,
      requirement = "Choose explicit Liberty views or a design with state for this variant.",
      message = tr(requirement, diction[requirement]);
    field.setCustomValidity(needsViews && native ? message : "");
    const hints = {
      full: tr("Use all available search operators.", "启用当前引擎的全部搜索算子。"),
      no_critical: tr("Skip structural rewrites on critical paths.", "跳过关键路径上的结构重构。"),
      no_sharing: tr("Skip rewrites of shared logic cones.", "跳过共享逻辑锥的重构。"),
      no_recovery: tr("Skip the area recovery pass.", "跳过面积回收步骤。"),
      no_compete: tr("Turn off adaptive policy competition.", "停用搜索策略之间的自适应竞争。"),
      no_both: tr("Disable critical-path rewrites and competition together.", "同时停用关键路径重构和自适应竞争。"),
    };
    $("variant-hint").textContent = variant + " · " + (needsViews ? message : hints[variant]);
  }
  function updateTheorem() {
    const fields = $("submit").elements,
      enabled = fields.theorem.value !== "off",
      needsViews = !$("tech-mode").value && /(^|\/)(nand\.txt|reference_nand\.v)$/.test(fields.input.value),
      text = "theorem search requires Liberty views and --effort quality",
      hint = tr(text, diction[text]);
    fields.theorem_disable.disabled = !enabled;
    fields.theorem.setCustomValidity(enabled && (fields.effort.value !== "quality" || needsViews) ? hint : "");
    $("theorem-hint").textContent = enabled ? hint : "";
  }
  function selectTechnology() {
    $("area-caption").textContent = areaCap($("tech-mode").value);
    for (const field of $("submit").querySelectorAll('.tech [name]:not([name="macro"])')) {
      field.closest("label").hidden = field.disabled = field.name !== $("tech-mode").value;
    }
    updateVariant();
    updateTheorem();
  }
  $("tech-mode").addEventListener("change", selectTechnology);
  $("variant").addEventListener("change", updateVariant);
  $("submit").elements.input.addEventListener("input", updateVariant);
  $("submit").elements.input.addEventListener("input", updateTheorem);
  $("submit").elements.effort.addEventListener("change", updateTheorem);
  $("submit").elements.theorem.addEventListener("change", updateTheorem);
  for (const [name, method] of [
    ["load", "open"],
    ["submit", "run"],
  ]) {
    $(name).onsubmit = async (e) => {
      e.preventDefault();
      const form = $(name),
        values = Object.fromEntries(new FormData(form));
      if (!values.macro?.trim()) delete values.macro;
      const btn = form.querySelector("[type=submit]");
      btn.disabled = true;
      try {
        if (method === "open") await open(values.output);
        else {
          await api("run", values);
          error("");
          await progress();
        }
        form.closest("dialog").close();
        form.querySelector(".error").textContent = "";
      } catch (err) {
        form.querySelector(".error").textContent =
          zh && Object.hasOwn(diction, err.message) ? diction[err.message] : err.message;
      } finally {
        btn.disabled = false;
      }
    };
  }
  document.addEventListener("click", async (event) => {
    const el = event.target.closest("button,[data-pick],[data-act]");
    if (!el) return;
    const point = el.closest("[data-pick]"),
      action = el.closest("[data-act]");
    if (el.id === "lang") {
      zh = !zh;
      display();
    } else if (el.hasAttribute("data-close")) el.closest("dialog").close();
    else if (el.id === "create" || el.hasAttribute("data-start")) $("create-dialog").showModal();
    else if (el.id === "open" || el.hasAttribute("data-open")) $("open-dialog").showModal();
    else if (el.hasAttribute("data-view")) {
      view = +el.dataset.view;
      display();
      window.scrollTo(0, 0);
      $("nav").children[view].scrollIntoView({ block: "nearest", inline: "nearest" });
    } else if (point) {
      pick = +point.dataset.pick;
      document
        .querySelectorAll("tr[data-pick]")
        .forEach((tr) => tr.classList.toggle("active", +tr.dataset.pick === pick));
      draw();
      if (point.tagName === "g")
        document.querySelector(`g[data-pick="${pick}"]`)?.focus({ preventScroll: true });
    } else if (action) {
      selectedAction = +action.dataset.act;
      const offset = document.querySelector(".scroll")?.scrollTop;
      $("content").innerHTML = stateReport(data.summary) + search();
      document.querySelector(".scroll").scrollTop = offset;
    } else if (el.hasAttribute("data-csv")) csv();
    else if (local && el.hasAttribute("data-net")) {
      const id = el.dataset.net || null;
      try {
        save(await api("download", { output, candidate: id }), (id || "mapped") + ".v");
      } catch (e) {
        error(e.message);
      }
    }
  });
  document.addEventListener("keydown", (e) => {
    if ((e.key === "Enter" || e.key === " ") && e.target.matches("g[data-pick]")) {
      e.preventDefault();
      e.target.dispatchEvent(new MouseEvent("click", { bubbles: true }));
    }
  });
  if (data)
    pick = Math.max(
      0,
      data.front.findIndex((p) => p.sha256 === data.summary.output_sha256),
    );
  display();
  window.addEventListener("resize", draw);
  if (local) {
    token = location.hash.slice(1);
    if (token) {
      sessionStorage.setItem("leansynth", token);
      history.replaceState(null, "", "/");
    } else token = sessionStorage.getItem("leansynth") || "";
    progress();
  }
})();
