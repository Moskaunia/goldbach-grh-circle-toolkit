# GammaStripLowerKit

## 归属与许可

- **许可**：Apache-2.0（与本仓其余模块一致）。
- **来源**：独立推导。四条定理全部由本台自行证明，未搬任何第三方源码。
- **生成模型**：DeepSeek Harness 会话，2026-12-10。模型与工具的确切版本见 PR 描述。
- **上游**：无。**不依赖 `Conjectures.*`**，只 `import Mathlib`（零外部假设）。

## 配套关系（本模块是下界，`GammaStripDecayKit` 是上界）

与 **`GammaStripDecayKit`** 是一对：

| 方向 | 模块 | 结论 |
|---|---|---|
| 上界 | `GoldbachCircleToolkit/GammaStripDecayKit.lean` | `‖Γ(σ+iy)‖² ≤ π(1+2π|y|) e^{-π|y|}`（`normSq_Gamma_strip_le`） |
| 下界 | **本模块** | 避开极点的紧竖条上 `∃ d > 0, d ≤ ‖Γ z‖`（`Gamma_norm_ge_on_compact`） |

围道平移两个方向都需要：上界管远处（让尾巴可积），下界管取留数的地方（保证被积函数不消失、
商式 `f/Γ` 的极点只来自 `f`）。两者拼起来才能说「`Γ` 在条带上被两个正常数夹住」。
两个模块**互相独立**：各自只 `import Mathlib`，谁都不依赖对方，也不依赖任何外部仓库的模块。
同时使用它们才得到「夹住」，但任一模块都能单独编译、单独核验。

## 模块内容

一个目标：把「紧集 + 连续 + 处处非零 ⇒ 正下界」这条极值论证**为 `Γ` 显式写出来**，
几何形状与极点信息都显式留在陈述里。

```lean
stripSet (a b R : ℝ) : Set ℂ                       -- {z : a ≤ Re z ≤ b, |Im z| ≤ R}

isCompact_stripSet (a b R : ℝ) :
  IsCompact (stripSet a b R)

mem_stripSet_iff (a b R : ℝ) (z : ℂ) :
  z ∈ stripSet a b R ↔ a ≤ z.re ∧ z.re ≤ b ∧ |z.im| ≤ R

Gamma_norm_ge_on_compact {a b R c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R) (hc : 0 < c)
  (h_away : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| ≤ R → ∀ n : ℕ, z ≠ -n) :
  ∃ d : ℝ, 0 < d ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| ≤ R → d ≤ ‖Complex.Gamma z‖

Gamma_normSq_ge_on_compact {a b R c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R) (hc : 0 < c)
  (h_away : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| ≤ R → ∀ n : ℕ, z ≠ -n) :
  ∃ d : ℝ, 0 < d ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| ≤ R →
    d ≤ Complex.normSq (Complex.Gamma z)
```

**⇒ 动机**：Mathlib 有 `Complex.continuousAt_Gamma` 与 `Complex.Gamma_ne_zero`，
但**没有把「紧条带上 `Γ` 有正下界」写成一条可直接引用的定理**。凡是要在条带上做
`f/Γ`、对数导数、或把 `1/Γ` 的估计并进误差项的论证，都得先补这一步 —— 而补它的
唯一障碍是「把极点排除」这件事在陈述里说清楚，属于纯簿记。

### 证明路线（三条机制，一个链条）

1. **几何**（`isCompact_stripSet`）：`stripSet a b R` 是紧盒子 `Icc a b ×ˢ Icc (-R) R`
   在拓扑同构 `ℂ ≃ ℝ × ℝ`（`Complex.equivRealProdCLM.toHomeomorph`）下的原像，
   紧性沿 `isCompact_preimage` 拉回。
2. **判据**（`mem_stripSet_iff`）：盒子写法与绝对值写法 `a ≤ Re z ∧ Re z ≤ b ∧ |Im z| ≤ R`
   之间互相转换，后续所有引理都用这个形式读写成员关系。
3. **极值**（`Gamma_norm_ge_on_compact`）：`‖Γ ·‖` 在紧集上连续（连续性来自
   `Complex.continuousAt_Gamma`，`h_away` 把极点排除，于是条带内每点都连续），
   由 `IsCompact.exists_isMinOn` 取到最小值点 `z₀`；`Complex.Gamma_ne_zero` 给出
   `Γ z₀ ≠ 0`，故 `‖Γ z₀‖ > 0`，取 `d = ‖Γ z₀‖`。
4. **模平方**（`Gamma_normSq_ge_on_compact`）：把第 3 步的 `d` 平方，
   用 `Complex.sq_norm`（`‖Γ z‖² = Complex.normSq (Γ z)`）改写。

## 证明规模与核验

| 文件 | 行数 | 备注 |
|---|---|---|
| `lean/GoldbachCircleToolkit/GammaStripLowerKit.lean` | 86 | 1 `def` + 4 `theorem`，0 `sorry` |
| `lean/Examples/GammaStripLowerKitDemo.lean` | 39 | 3 条端到端调用 |

- **公理**：`#print axioms` 实测 `[propext, Classical.choice, Quot.sound]`
  （`Gamma_norm_ge_on_compact` 与 `Gamma_normSq_ge_on_compact` 各查一次）。
- **本地验证**：模块 `lake env lean` exit 0（32.9 s，olean 191480 B）；Demo exit 0（32.2 s，零警告）。
  Lean 4.36.0，Mathlib 按 `lake-manifest.json` 锁定。
- **复现**（Demo 要 `import` 模块，必须先出 olean 再置 `LEAN_PATH`；**`-R` 必须指向工具包自己的
  `lean/` 根，指到 `goldbach-work/lean` 会报 `input file must be contained in root directory`**）：
  ```powershell
  $kit = "<toolkit>/lean"
  $env:LEAN_PATH = "<toolkit>/build"
  cd <goldbach-work>/lean
  lake env lean -o "<toolkit>/build/GoldbachCircleToolkit/GammaStripLowerKit.olean" -R $kit "$kit/GoldbachCircleToolkit/GammaStripLowerKit.lean"
  lake env lean -R $kit "$kit/Examples/GammaStripLowerKitDemo.lean"
  ```
- **静态守卫**：无 `sorry`、`admit`、`axiom`、`opaque`、`unsafe`、`partial`、`native_decide`、
  `bv_decide`、`attribute`、`set_option`、`macro`/`elab`/`syntax`；无双引号、无 `«»`、
  无紧贴字母数字的 `%`；正文里除首行外不出现 `import`。
- **撞名**：五条名字在 `import Mathlib` 之后的根 namespace 下全部 `unknown identifier`
  ⇒ 与 Mathlib 无冲突，加 `namespace GoldbachCircleToolkit` 后不产生歧义（Demo 里
  `open GoldbachCircleToolkit` 直接解析成功）。

## 搬运说明（本模块与源文件的关系）

正文**逐字**来自本仓 `lean/Conjectures/GammaStrip/GammaStripLower.lean`（79 行），
本次只做三处纯包装改动：

1. 文件头的 `/-! … -/` 模块文档块换成 Apache-2.0 版权块注释；
2. `namespace GammaStripLower` → `namespace GoldbachCircleToolkit`（`end` 同步）；
3. `import` 只留 `import Mathlib`（源文件本来也只有这一行）。

`_mk.py` 内置断言：剥掉这三处改动后逐行 `==` 原文对应段（63 行全等，exit 0）。
行尾统一为 LF（源文件是 CRLF，行内文字不变），与工具包现有模块一致。
唯一的编译警告是源文件自带的 `linter.unusedVariables`（`ha`、`hc` 未被引用），
按「逐字照抄」原则保留、未修改。

## 用法

```lean
import GoldbachCircleToolkit.GammaStripLowerKit

open GoldbachCircleToolkit
-- 模形式下界：Gamma_norm_ge_on_compact (a := 1) (b := 2) (R := 3) (c := 1) h0a hab h0R h0c h_away
-- 模平方形式：Gamma_normSq_ge_on_compact … （下界是平方）
-- 条带成员判据：mem_stripSet_iff a b R z
```

`h_away` 的典型写法（条带完全落在右半平面时）：`intro z h1 _ _ n hz;`
`have : (1 : ℝ) ≤ (-(n : ℂ)).re := by rw [← hz]; exact h1`，再用 `Nat.cast_nonneg` 与
`linarith` 收尾。
