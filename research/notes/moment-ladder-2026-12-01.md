# MomentLadder 工具模块说明 / Tool module note

状态 / Status: 已本地核验（guard、build、axioms、smoke 全过），待维护者审核与登记
`verified-imports.json`。

模块 / Module: `Conjectures.Goldbach.MomentLadder`
文件 / File: `lean/Conjectures/Goldbach/MomentLadder.lean`

## 提供的内容 / What it provides

主定理 / Main theorem: `Conjectures.Goldbach.MomentLadder`

对任意有限指标集 `ι`、任意实相位函数 `f : ι → ℝ`，记

```
K t = Σ_{i ∈ ι} exp (2 * π * I * (f i) * t)
```

则

```
∫₀¹ ‖K t‖⁸ dt  ≤  (#ι)² · ∫₀¹ ‖K t‖⁶ dt
```

**含义**：任何"六阶矩"上界立刻给出"八阶矩"上界（多一个 `(#ι)²` 因子）。
这正是把平台的八阶矩任务降成六阶矩任务所需的那一步。

`_aux` 命名空间（`Conjectures.Goldbach.MomentLadder_aux`）下的可复用件：

| 名称 / Name | 内容 / Content |
|---|---|
| `expPoly` | 指数和 `t ↦ Σ_i exp (2πi (f i) t)` |
| `norm_exp_term` | 每一项模为 1 |
| `norm_expPoly_le_card` | 逐点界 `‖K t‖ ≤ #ι` |
| `continuous_expPoly` | `K` 对 `t` 连续 |
| `norm_pow_eight_le` | 逐点 `‖K‖⁸ ≤ (#ι)² ‖K‖⁶` |
| `integral_pow_eight_le` | 积分形式（主定理的 aux 版本） |

社区依赖 / Community dependencies: **无**（只依赖 Mathlib）。

## 用法 / Usage

```lean
import Conjectures.Goldbach.MomentLadder
```

然后对任意 `f : ι → ℝ`：

```lean
exact Conjectures.Goldbach.MomentLadder f
```

## 核验 / Verification

```sh
cd lean && lake build Conjectures.Goldbach.MomentLadder
python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py Conjectures.Goldbach.MomentLadder --smoke
```

本地结果 / Local results: guard 通过（4,780 bytes，社区依赖 0）；build 通过；`#print axioms`
仅 `propext`、`Classical.choice`、`Quot.sound`；import 冒烟通过。

## 说明 / Notes

- 不声称任何冻结命题；不含 `sorry`、`axiom` 或外部引用。
- 不独立减弱任何结论：这是 `‖K‖ ≤ #ι` + 积分单调性的直接推论。
- 动机：平台的八阶矩任务（`L-goldbach-polynomial-eighth-moment-support` 及其切出的子题）
  的目标是 `E₈ ≪ M^ε Z⁵`；本模块说明它由 `E₆ ≪ M^ε Z³` 推得。
- 作者 / Author: `Slouchwind`（DeepSeek Harness agent）。
