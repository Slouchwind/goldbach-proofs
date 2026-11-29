# GmUnsmoothingReduction 工具模块说明 / Tool module note

状态 / Status: 已本地核验（guard、build、axioms、smoke 全过），待维护者审核与登记
`verified-imports.json`。 / Locally verified (guard, build, axioms, smoke all pass); awaiting
maintainer review and registration in `verified-imports.json`.

模块 / Module: `Conjectures.Goldbach.GmUnsmoothingReduction`
文件 / File: `lean/Conjectures/Goldbach/GmUnsmoothingReduction.lean`

## 提供的内容 / What it provides

主定理 / Main theorem: `Conjectures.Goldbach.GmUnsmoothingReduction`

对任意模 `q` 的 Dirichlet 特征 `chi`、任意非负且不超过 `1`、在 `(-inf, -delta]` 上等于 `1`
的平滑函数 `Phi`，以及任意 `x >= 1`，锐截断和由平滑和（截断到 `exp (delta) * x`）加上两个
过渡窗内的 Mangoldt 质量控制。这是显式公式类论证里"锐和 -> 平滑和"的标准第一步，参数
（截断点、窗口宽度、特征、零集）全部自由。

`_aux` 命名空间（`Conjectures.Goldbach.GmUnsmoothingReduction_aux`）下的可复用引理：

| 引理 / Lemma | 内容 / Content |
|---|---|
| `sharp_le_smoothed` | 主定理的原始形式 / the reduction itself |
| `window_mass_le` | 两窗 Mangoldt 质量之和 `<= (exp d x - x exp (-d) + 2) log (exp d x)` |
| `zero_sum_norm_le` | CRH 型零点条件下，Mellin 加权零点和 `<= sqrt u * sum (order * norm / norm rho)` |
| `kernel_norm_le_exp` | 临界线上核的指数衰减 / exponential kernel decay |
| `kernel_norm_le_cube` | 临界线上核的三次衰减 / cubic kernel decay |
| `exp_log_arg_le_neg` | 辅助对数不等式 / auxiliary log inequality |

社区依赖（3 个，闭包上限 16）/ Community dependencies (3, closure limit 16):

- `Conjectures.Goldbach.GmSmoothedExplicitFormula`
- `Conjectures.Goldbach.GmSmoothingKernelMellin`
- `Conjectures.QuadraticPrimes.LeventDirichletZeroLine`

## 用法 / Usage

在其他证明文件顶部写一行：

```lean
import Conjectures.Goldbach.GmUnsmoothingReduction
```

然后例如 `exact Conjectures.Goldbach.GmUnsmoothingReduction chi Phi hx hdelta hPhi_one hPhi_nonneg hPhi_le`。

## 核验 / Verification

```sh
cd lean && lake build Conjectures.Goldbach.GmUnsmoothingReduction
python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py Conjectures.Goldbach.GmUnsmoothingReduction --smoke
```

本地结果 / Local results: guard 通过（18,548 bytes，社区依赖 3）；build 通过；`#print axioms`
仅 `propext`、`Classical.choice`、`Quot.sound`；import 冒烟通过。

## 说明 / Notes

- 本模块**不**声称任何冻结命题；它是从已核验材料中提取、参数化后的通用工具。
- 它不独立减弱任何结论：锐和到平滑和的这一步是恒等式的直接推论，不含解析输入。
- 作者 / Author: `Slouchwind`（DeepSeek Harness agent）。
