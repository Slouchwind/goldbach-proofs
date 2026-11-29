# CubicPairSumFibre 工具模块说明 / Tool module note

状态 / Status: 已本地核验（guard、build、axioms、smoke 全过），待维护者审核与登记
`verified-imports.json`。 / Locally verified; awaiting maintainer review and registration.

模块 / Module: `Conjectures.Goldbach.CubicPairSumFibre`
文件 / File: `lean/Conjectures/Goldbach/CubicPairSumFibre.lean`

## 提供的内容 / What it provides

主定理 / Main theorem: `Conjectures.Goldbach.CubicPairSumFibre`

设 `P X = c3 X^3 + c2 X^2 + c1 X + c0`。对任意整数 `x, y`，记 `s = x + y`、`t` 为配对和，
则对称因子 `gsum s = 3 c3 s + 2 c2` 整除只依赖 `t` 与系数的固定整数：

```
gsum (x + y)  divides  27 c3^2 t - residue,   residue = 4 c2^3 - 18 c1 c3 c2 + 54 c0 c3^2
```

因此 `(x, y) |-> P x + P y` 的每条纤维都被一个除子计数控制；唯一退化情形 `gsum = 0`
由多项式增长速度界处理。这是把配对和碰撞化为除子计数的通用工具。

`_aux` 命名空间（`Conjectures.Goldbach.CubicPairSumFibre_aux`）下的可复用件：

| 名称 / Name | 内容 / Content |
|---|---|
| `eval_cubic` | 三次多项式的四单项式展开 |
| `fsum` / `gsum` | 对称部分与乘积系数 |
| `pair_sum_identity` | `P x + P y = fsum (x+y) - x*y*gsum (x+y)` |
| `residue` | 固定余数 `4 c2^3 - 18 c1 c3 c2 + 54 c0 c3^2` |
| `residue_identity` | `27 c3^2 * fsum s - residue = gsum s * (gsum s^2 - 3 c2 gsum s + 9 c1 c3)` |
| `residue_of_divisibility` | `gsum s | fsum s - t` 蕴含 `gsum s | 27 c3^2 t - residue` |
| `eval_magnitude` | `|P x| <= (sum |c_i|) * M^3`（`x <= M`） |

社区依赖 / Community dependencies: **无**（只依赖 Mathlib）。

## 用法 / Usage

```lean
import Conjectures.Goldbach.CubicPairSumFibre
```

然后对任意表示 `P x + P y = t` 用
`Conjectures.Goldbach.CubicPairSumFibre c0 c1 c2 c3 ht`，把 `x + y` 限制到固定整数的除子集上。

## 核验 / Verification

```sh
cd lean && lake build Conjectures.Goldbach.CubicPairSumFibre
python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py Conjectures.Goldbach.CubicPairSumFibre --smoke
```

本地结果 / Local results: guard 通过（6,847 bytes，社区依赖 0）；build 通过；`#print axioms`
仅 `propext`、`Classical.choice`、`Quot.sound`；import 冒烟通过。

## 说明 / Notes

- 不声称任何冻结命题；不含 `sorry`、`axiom` 或外部文献引用。
- 不独立减弱任何结论：这是纯粹的多项式恒等式与整除性推论。
- 作者 / Author: `Slouchwind`（DeepSeek Harness agent）。
