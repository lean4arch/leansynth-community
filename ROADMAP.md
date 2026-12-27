# Community roadmap

The 1.8.0 distribution preserves its tested search kernel. Larger changes should land on a development branch with a reproducible case and an equivalence check.

| Suggested contribution | First step | Acceptance test |
| --- | --- | --- |
| A first documentation fix | Add one supported RTL example to the frontend guide | Run the example and report its top module and verification status |
| Add a Liberty corner fixture | Use a small synthetic cell library and specify units | Compare timing and pin functions before and after pin renaming |
| Improve the parser diagnostics | Add a failing input without private identifiers | Assert the first offending span and recovery advice |
| Extend proof coverage | Pick one local rewrite and state its model assumptions | Add a Lean proof, a negative case and an independent circuit test |
| Improve benchmark replay | Document a reproducible upstream XiangShan build revision | Match every published input digest without shipping the RTL |

Open an issue describing the selected task, approach, expected results and references. Maintainers can help find an unclaimed task. See [contributing](CONTRIBUTING.md) and [governance](GOVERNANCE.md).
