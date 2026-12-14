/-
Copyright (c) 2026 Moskaunia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moskaunia
-/
import Mathlib

/-!
# A rational enclosure for the `kappa = 2` Buchstab pair at `s = 5`

`GoldbachCircleToolkit.BuchstabK2.f2_five_bounds` is a **conditional** two-sided
rational bound on the `kappa = 2` Buchstab (delay-equation) layer constant at `s = 5`:

* `0.539 < (2 / 25) * (integral of the integrand over (beta - 1)..4)`;
* `(2 / 25) * (same integral) < 0.631`.

The hypotheses are `4.2664 < beta` and `beta < 4.2665`: `beta` plays the role of the
second branch point `beta_2 = 4.266450`. The literature (Diamond-Halberstam-Richert 1988,
Appendix III p. 345) gives `beta_2` only as a decimal, with no defining equation, so the
value cannot be discharged inside the library and the theorem has to stay conditional.

The integrand is `integrand s = A2 * (s + 1) / (s ^ 2 * bPoly s)` with
`bPoly u = 4 - 2 log (u / 2) - 8 / u + 4 / u ^ 2` and `A2 = 8 exp (2 gamma)`: this is the
slab-2 closed form `sigma2 u = (u ^ 2 / A2) * bPoly u` together with `F = 1 / sigma2`,
after the change of variable `s = t - 1` (carried out on paper) in
`f2 5 = (2 / 25) * (integral of t * F (t - 1) over beta_2..5)`.

Proof route: `bPoly' u = -2 (u - 2) ^ 2 / u ^ 3 <= 0` makes `integrand` antitone on each of
`[3.2664, 3.6]` and `[3.6, 4]`, and endpoint enclosures give `6.962 <= integral <= 7.547`,
i.e. the strictly tighter `0.55696 < (2 / 25) * integral < 0.60376` that the proof consumes.

Known gaps. (1) `beta_2` has no defining equation, hence the conditional statement.
(2) The change of variable `s = t - 1` is not formalised. (3) Only slab 2 of the pair is
covered, so `f2 6` and `alpha_2` (which need slab 3 of `sigma2`) are out of scope.
(4) Dependency: `Mathlib` only.

出处：本文件的 101 行搬迁段（`section` 至 `end`，命名空间 `ChenSections.EulerGamma`）
逐字节取自同仓 `lean/GoldbachCircleToolkit/BuchstabSquareKit.lean`（同一作者，Apache-2.0），
其上游为 `goldbach-proofs` 的 `lean/Conjectures/TwinPrimes/ChenTailGrh.lean` 第 7–107 行；
本文件新增的是其余全部声明。命名空间保留为 `ChenSections.EulerGamma` 以便与上游逐行 diff。
-/
section
namespace ChenSections.EulerGamma
open Filter Real
open scoped Topology
private theorem log_step {x : ℝ} (hx : 1 ≤ x) :
    1 / (2 * (x+1) * (x+2)) ≤ log (x+1) - log x - 1/(x+1) ∧
    log (x+1) - log x - 1/(x+1) ≤ 1 / (2*x*(x+1)) := by
  let u := 1 / (2*x+1)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu' : u < 1 := by dsimp [u]; apply (div_lt_one (by linarith)).mpr; linarith
  have hid : (1+u)/(1-u) = (x+1)/x := by
    dsimp [u]
    field_simp
    nlinarith
  have lo := Real.sum_range_le_log_div hu hu' 1
  have hi := Real.log_div_le_sum_range_add hu hu' 1
  rw [hid, Real.log_div (by linarith) (by linarith)] at lo hi
  norm_num at lo hi
  have hlo : 1 / (2*(x+1)*(x+2)) + 1/(x+1) ≤ 2*u := by
    dsimp [u]
    field_simp
    nlinarith
  have hhi : 2*(u + u^3/(1-u^2)) = 1/(2*x*(x+1)) + 1/(x+1) := by
    have hxpos : 0 < x := by linarith
    dsimp [u]
    field_simp
    ring_nf
    field_simp
    ring
  constructor <;> linarith
private noncomputable def lowerApprox (n : ℕ) : ℝ :=
  (harmonic (n+1) : ℝ) - log (n+1) - (1/2)/((n:ℝ)+1)
private noncomputable def upperApprox (n : ℕ) : ℝ :=
  (harmonic (n+1) : ℝ) - log (n+1) - (1/2)/((n:ℝ)+2)
private theorem lower_mono : Monotone lowerApprox := by
  apply monotone_nat_of_le_succ
  intro n
  have h := (log_step (x := (n:ℝ)+1) (by linarith [Nat.cast_nonneg (α := ℝ) n])).2
  have hid : (1/2)/(n+1:ℝ) - (1/2)/(n+1+1:ℝ) = 1/(2*(n+1)*(n+1+1):ℝ) := by
    field_simp
    ring
  unfold lowerApprox
  rw [harmonic_succ (n+1)]
  push_cast
  simp only [one_div] at h hid ⊢
  linarith [hid]
private theorem upper_anti : Antitone upperApprox := by
  apply antitone_nat_of_succ_le
  intro n
  have h := (log_step (x := (n:ℝ)+1) (by linarith [Nat.cast_nonneg (α := ℝ) n])).1
  have hid : (1/2)/(n+2:ℝ) - (1/2)/(n+1+2:ℝ) =
      1/(2*(n+1+1)*(n+1+2):ℝ) := by
    field_simp
    ring
  unfold upperApprox
  rw [harmonic_succ (n+1)]
  push_cast
  simp only [one_div] at h hid ⊢
  linarith [hid]
theorem harmonic_enclosure (n : ℕ) :
    (harmonic (n+1) : ℝ) - log (n+1) - (1/2)/((n:ℝ)+1) ≤ eulerMascheroniConstant ∧
    eulerMascheroniConstant ≤ (harmonic (n+1) : ℝ) - log (n+1) - (1/2)/((n:ℝ)+2) := by
  have hh := tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
  have hl := (tendsto_const_div_atTop_nhds_zero_nat (1/2:ℝ)).comp (tendsto_add_atTop_nat 1)
  have hu := (tendsto_const_div_atTop_nhds_zero_nat (1/2:ℝ)).comp (tendsto_add_atTop_nat 2)
  have hlo : Tendsto lowerApprox atTop (𝓝 eulerMascheroniConstant) := by
    unfold lowerApprox
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, sub_zero] using hh.sub hl
  have hhi : Tendsto upperApprox atTop (𝓝 eulerMascheroniConstant) := by
    unfold upperApprox
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, sub_zero] using hh.sub hu
  exact ⟨lower_mono.ge_of_tendsto hlo n, upper_anti.le_of_tendsto hhi n⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem harmonic_512 : (6.81651653 : ℚ) < harmonic 512 ∧ harmonic 512 < 6.81651654 := by
  decide +kernel
theorem gamma_bounds :
    (0.577215 : ℝ) < eulerMascheroniConstant ∧ eulerMascheroniConstant < 0.577218 := by
  have h := harmonic_enclosure 511
  change (harmonic 512 : ℝ) - log (511+1) - (1/2)/(511+1) ≤ eulerMascheroniConstant ∧
    eulerMascheroniConstant ≤ (harmonic 512 : ℝ) - log (511+1) - (1/2)/(511+2) at h
  have l : log (512:ℝ) = 9*log 2 := by
    rw [show (512:ℝ) = 2^9 by norm_num, Real.log_pow]; norm_num
  have hlo : ((6.81651653:ℚ):ℝ) < (harmonic 512:ℝ) := Rat.cast_lt.mpr harmonic_512.1
  have hhi : (harmonic 512:ℝ) < ((6.81651654:ℚ):ℝ) := Rat.cast_lt.mpr harmonic_512.2
  generalize he : harmonic 512 = H at h hlo hhi
  norm_num at h hlo hhi
  rw [l] at h
  constructor <;> linarith [h.1, h.2, Real.log_two_gt_d9, Real.log_two_lt_d9]
theorem exp_gamma_bounds :
    (1.78107 : ℝ) < exp eulerMascheroniConstant ∧ exp eulerMascheroniConstant < 1.78108 := by
  have h₁ := Real.log_div_le_sum_range_add (x := 78107/278107) (by norm_num) (by norm_num) 8
  have h₂ := Real.sum_range_le_log_div (x := 78108/278108) (by norm_num) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at h₁ h₂
  constructor
  · apply (log_lt_iff_lt_exp (by norm_num)).mp
    linarith [gamma_bounds.1]
  · apply (lt_log_iff_exp_lt (by norm_num)).mp
    linarith [gamma_bounds.2]
end ChenSections.EulerGamma
end
namespace GoldbachCircleToolkit.BuchstabK2

open Real MeasureTheory intervalIntegral

/-- `A_2 = (2 e^gamma)^2 * Gamma 3 = 8 e^(2 gamma)`: the normalising constant of the
kappa = 2 initial branch, where `sigma u = u^2 / A_2` on `0 < u <= 2`. -/
noncomputable def A2 : ℝ := (2 * Real.exp Real.eulerMascheroniConstant) ^ 2 * 2

theorem two_exp_gamma_bounds :
    (3.56214 : ℝ) < 2 * Real.exp Real.eulerMascheroniConstant ∧
      2 * Real.exp Real.eulerMascheroniConstant < (3.56216 : ℝ) := by
  have h := ChenSections.EulerGamma.exp_gamma_bounds
  constructor <;> linarith [h.1, h.2]

theorem A2_bounds : (25.3776 : ℝ) < A2 ∧ A2 < (25.378 : ℝ) := by
  obtain ⟨h1, h2⟩ := two_exp_gamma_bounds
  have hx0 : (0 : ℝ) < 2 * Real.exp Real.eulerMascheroniConstant := by linarith
  have hlo : (25.3776 : ℝ) < (2 * Real.exp Real.eulerMascheroniConstant) ^ 2 * 2 := by
    have h3 : (3.56214 : ℝ) * 3.56214 < 3.56214 * (2 * Real.exp Real.eulerMascheroniConstant) :=
      mul_lt_mul_of_pos_left h1 (by norm_num)
    have h4 : (3.56214 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)
        < (2 * Real.exp Real.eulerMascheroniConstant)
          * (2 * Real.exp Real.eulerMascheroniConstant) :=
      mul_lt_mul_of_pos_right h1 hx0
    have hnum : (25.37766 : ℝ) < 3.56214 * 3.56214 * 2 := by norm_num
    nlinarith [h3, h4, hnum]
  have hhi : (2 * Real.exp Real.eulerMascheroniConstant) ^ 2 * 2 < (25.378 : ℝ) := by
    have h3 : (2 * Real.exp Real.eulerMascheroniConstant)
          * (2 * Real.exp Real.eulerMascheroniConstant)
        < (2 * Real.exp Real.eulerMascheroniConstant) * 3.56216 :=
      mul_lt_mul_of_pos_left h2 hx0
    have h4 : (2 * Real.exp Real.eulerMascheroniConstant) * (3.56216 : ℝ)
        ≤ 3.56216 * 3.56216 :=
      mul_le_mul_of_nonneg_right h2.le (by norm_num)
    have hnum : (3.56216 : ℝ) * 3.56216 * 2 < 25.37797 := by norm_num
    nlinarith [h3, h4, hnum]
  unfold A2
  exact ⟨hlo, hhi⟩

/-- Closed form of the `kappa = 2` sigma function on the second slab `[2,4]`, from one
elementary quadrature: the delayed argument `t - 2` lands in `(0,2]`, where `sigma = u^2 / A_2`,
so `sigma_2 u = (u^2 / A_2) * (4 - 2 log(u/2) - 8/u + 4/u^2)`. -/
noncomputable def sigma2 (u : ℝ) : ℝ :=
  (u ^ 2 / A2) * (4 - 2 * Real.log (u / 2) - 8 / u + 4 / u ^ 2)

theorem sigma2_at_two : sigma2 2 = 4 / A2 := by
  unfold sigma2
  rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.log_one]
  norm_num


/-! ### 有理对数界（几何级数；n=4 与 n=5 两项界） -/

theorem log_16332_bounds :
    (0.4905 : ℝ) < Real.log (4083 / 2500) ∧ Real.log (4083 / 2500) < (0.4906 : ℝ) := by
  have h0 : (0 : ℝ) ≤ 1583 / 6583 := by norm_num
  have h1 : (1583 / 6583 : ℝ) < 1 := by norm_num
  have hid : (1 + 1583 / 6583) / (1 - 1583 / 6583) = (4083 / 2500 : ℝ) := by norm_num
  have hlow : (0.4905 : ℝ) < 2 * (∑ i ∈ Finset.range 4,
      (1583 / 6583 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) := by
    norm_num [Finset.sum_range_succ]
  have hup : 2 * (∑ i ∈ Finset.range 4, (1583 / 6583 : ℝ) ^ (2 * i + 1) / (2 * i + 1))
      + 2 * ((1583 / 6583 : ℝ) ^ 9 / (1 - (1583 / 6583 : ℝ) ^ 2)) < (0.4906 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hA := Real.sum_range_le_log_div h0 h1 4
  have hB := Real.log_div_le_sum_range_add h0 h1 4
  rw [hid] at hA hB
  constructor
  · linarith
  · linarith

theorem log_9_5_bounds :
    (0.5877 : ℝ) < Real.log (9 / 5) ∧ Real.log (9 / 5) < (0.5879 : ℝ) := by
  have h0 : (0 : ℝ) ≤ 2 / 7 := by norm_num
  have h1 : (2 / 7 : ℝ) < 1 := by norm_num
  have hid : (1 + 2 / 7) / (1 - 2 / 7) = (9 / 5 : ℝ) := by norm_num
  have hlow : (0.5877 : ℝ) < 2 * (∑ i ∈ Finset.range 5,
      (2 / 7 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) := by
    norm_num [Finset.sum_range_succ]
  have hup : 2 * (∑ i ∈ Finset.range 5, (2 / 7 : ℝ) ^ (2 * i + 1) / (2 * i + 1))
      + 2 * ((2 / 7 : ℝ) ^ 11 / (1 - (2 / 7 : ℝ) ^ 2)) < (0.5879 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hA := Real.sum_range_le_log_div h0 h1 5
  have hB := Real.log_div_le_sum_range_add h0 h1 5
  rw [hid] at hA hB
  constructor
  · linarith
  · linarith

/-! ### kappa = 2 的 sigma 在 slab-2 上的代数部分 -/

noncomputable def bPoly (u : ℝ) : ℝ := 4 - 2 * Real.log (u / 2) - 8 / u + 4 / u ^ 2

theorem le_bPoly_of_log_le {s L : ℝ} (h : Real.log (s / 2) ≤ L) :
    4 - 2 * L - 8 / s + 4 / s ^ 2 ≤ bPoly s := by
  unfold bPoly
  linarith

theorem bPoly_le_of_le_log {s L : ℝ} (h : L ≤ Real.log (s / 2)) :
    bPoly s ≤ 4 - 2 * L - 8 / s + 4 / s ^ 2 := by
  unfold bPoly
  linarith

set_option maxHeartbeats 800000 in
theorem bPoly_continuousOn : ContinuousOn bPoly (Set.Icc (3.2664 : ℝ) 4) := by
  have hlog : ContinuousOn (fun s : ℝ => Real.log (s / 2)) (Set.Icc (3.2664 : ℝ) 4) := by
    have hdiv : ContinuousOn (fun s : ℝ => s / 2) (Set.Icc (3.2664 : ℝ) 4) := by fun_prop
    refine Real.continuousOn_log.comp hdiv ?_
    intro x hx
    have hx0 : (0 : ℝ) < x := by linarith [hx.1]
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    positivity
  have hinv : ContinuousOn (fun s : ℝ => 8 / s) (Set.Icc (3.2664 : ℝ) 4) := by
    refine ContinuousOn.div continuousOn_const continuousOn_id ?_
    intro x hx
    exact (by linarith [hx.1] : (0 : ℝ) < x).ne'
  have hinv2 : ContinuousOn (fun s : ℝ => 4 / s ^ 2) (Set.Icc (3.2664 : ℝ) 4) := by
    refine ContinuousOn.div continuousOn_const (continuousOn_id.pow 2) ?_
    intro x hx
    have hx0 : (0 : ℝ) < x := by linarith [hx.1]
    exact pow_ne_zero 2 hx0.ne'
  unfold bPoly
  exact ((continuousOn_const.sub (hlog.const_mul 2)).sub hinv).add hinv2

set_option maxHeartbeats 800000 in
theorem bPoly_hasDerivAt (u : ℝ) (hu : 0 < u) :
    HasDerivAt bPoly (-2 * (u - 2) ^ 2 / u ^ 3) u := by
  have hu0 : u ≠ 0 := hu.ne'
  have hhalf : u / 2 ≠ 0 := by positivity
  have hlog : HasDerivAt (fun v : ℝ => Real.log (v / 2)) ((1 / 2) / (u / 2)) u :=
    ((hasDerivAt_id u).div_const 2).log hhalf
  have hinv : HasDerivAt (fun v : ℝ => v⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu0
  have hinv2 : HasDerivAt (fun v : ℝ => (v ^ 2)⁻¹)
      (-((2 : ℝ) * u ^ (2 - 1)) / (u ^ 2) ^ 2) u :=
    (hasDerivAt_pow 2 u).inv (by positivity)
  have h := (((hasDerivAt_const (x := u) (c := (4 : ℝ))).sub (hlog.const_mul 2)).sub
      (hinv.const_mul 8)).add (hinv2.const_mul 4)
  have hd : 0 - 2 * (1 / 2 / (u / 2)) - 8 * -(u ^ 2)⁻¹ + 4 * (-(2 * u ^ (2 - 1)) / (u ^ 2) ^ 2)
      = -2 * (u - 2) ^ 2 / u ^ 3 := by
    field_simp
    ring
  rw [hd] at h
  unfold bPoly
  exact h

/-! ### b 在两个小块上的下界（只用于除法与单调判据） -/

set_option maxHeartbeats 800000 in
theorem bPoly_ge_A {s : ℝ} (h1 : 3.2664 ≤ s) (h2 : s ≤ 3.6) : (0.7 : ℝ) ≤ bPoly s := by
  have hs0 : (0 : ℝ) < s := by linarith
  have hs2 : (0 : ℝ) < s ^ 2 := by positivity
  have hlog : Real.log (s / 2) ≤ (0.5879 : ℝ) := by
    have h2' : s / 2 ≤ (9 / 5 : ℝ) := by linarith
    exact le_trans (Real.log_le_log (by linarith) h2') (le_of_lt log_9_5_bounds.2)
  have hb : 4 - 2 * 0.5879 - 8 / s + 4 / s ^ 2 ≤ bPoly s := le_bPoly_of_log_le hlog
  have hmid : (0.7 : ℝ) ≤ 4 - 2 * 0.5879 - 8 / s + 4 / s ^ 2 := by
    field_simp
    nlinarith [h1, h2, sq_nonneg (s - 3.2664)]
  linarith

set_option maxHeartbeats 800000 in
theorem bPoly_ge_B {s : ℝ} (h1 : 3.6 ≤ s) (h2 : s ≤ 4) : (0.6 : ℝ) ≤ bPoly s := by
  have hs0 : (0 : ℝ) < s := by linarith
  have hs2 : (0 : ℝ) < s ^ 2 := by positivity
  have hlog : Real.log (s / 2) ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
  have hb : 4 - 2 * Real.log 2 - 8 / s + 4 / s ^ 2 ≤ bPoly s := le_bPoly_of_log_le hlog
  have hl2 : Real.log 2 < (0.6931472 : ℝ) := by
    have h := Real.log_two_lt_d9
    linarith
  have hmid : (0.6 : ℝ) ≤ 4 - 2 * 0.6931472 - 8 / s + 4 / s ^ 2 := by
    field_simp
    nlinarith [h1, h2]
  linarith

/-! ### 被积函数、连续性、单调性 -/

noncomputable def integrand (s : ℝ) : ℝ := A2 * (s + 1) / (s ^ 2 * bPoly s)

set_option maxHeartbeats 800000 in
theorem integrand_continuousOn : ContinuousOn integrand (Set.Icc (3.2664 : ℝ) 4) := by
  have hb := bPoly_continuousOn
  have hnum : ContinuousOn (fun s : ℝ => A2 * (s + 1)) (Set.Icc (3.2664 : ℝ) 4) :=
    ((continuousOn_id.add_const 1).const_mul A2)
  have hden : ContinuousOn (fun s : ℝ => s ^ 2 * bPoly s) (Set.Icc (3.2664 : ℝ) 4) :=
    ContinuousOn.mul (continuousOn_id.pow 2) hb
  unfold integrand
  refine ContinuousOn.div hnum hden ?_
  intro x hx
  have hx0 : (3.2664 : ℝ) ≤ x := hx.1
  have hx4 : x ≤ 4 := hx.2
  have hbx : (0 : ℝ) < bPoly x := by
    by_cases h : x ≤ 3.6
    · linarith [bPoly_ge_A hx0 h]
    · push Not at h
      linarith [bPoly_ge_B h.le hx4]
  have hx2 : (0 : ℝ) < x ^ 2 := by positivity
  exact (mul_pos hx2 hbx).ne'

set_option maxHeartbeats 800000 in
theorem integrand_hasDerivAt (u : ℝ) (hu : 0 < u) (hb : 0 < bPoly u) :
    HasDerivAt integrand
      ((A2 * (u ^ 2 * bPoly u)
          - A2 * (u + 1) * (2 * u ^ (2 - 1) * bPoly u + u ^ 2 * (-2 * (u - 2) ^ 2 / u ^ 3)))
        / (u ^ 2 * bPoly u) ^ 2) u := by
  have hnum : HasDerivAt (fun s : ℝ => A2 * (s + 1)) A2 u := by
    have h1 : HasDerivAt (fun s : ℝ => s + 1) 1 u := by
      simpa using (hasDerivAt_id u).add_const 1
    simpa using h1.const_mul A2
  have hden : HasDerivAt (fun s : ℝ => s ^ 2 * bPoly s)
      (2 * u ^ (2 - 1) * bPoly u + u ^ 2 * (-2 * (u - 2) ^ 2 / u ^ 3)) u :=
    (hasDerivAt_pow 2 u).mul (bPoly_hasDerivAt u hu)
  have hne : u ^ 2 * bPoly u ≠ 0 := by positivity
  unfold integrand
  exact hnum.div hden hne

set_option maxHeartbeats 800000 in
theorem integrand_deriv_nonpos_A {u : ℝ} (h1 : 3.2664 < u) (h2 : u < 3.6) :
    deriv integrand u ≤ 0 := by
  have hu : (0 : ℝ) < u := by linarith
  have hb : (0.7 : ℝ) ≤ bPoly u := bPoly_ge_A h1.le h2.le
  have hbpos : (0 : ℝ) < bPoly u := by linarith
  rw [(integrand_hasDerivAt u hu hbpos).deriv]
  have hD : (0 : ℝ) < (u ^ 2 * bPoly u) ^ 2 := by positivity
  have hcrit : 2 * (u + 1) * (u - 2) ^ 2 ≤ bPoly u * (u ^ 2 * (u + 2)) := by
    have hb' : (0.7 : ℝ) * (u ^ 2 * (u + 2)) ≤ bPoly u * (u ^ 2 * (u + 2)) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    have hL : 2 * (u + 1) * (u - 2) ^ 2 ≤ (0.7 : ℝ) * (u ^ 2 * (u + 2)) := by
      nlinarith [h1, h2]
    linarith
  have hu3 : (0 : ℝ) < u ^ 3 := by positivity
  have hmul :
      (A2 * (u ^ 2 * bPoly u)
          - A2 * (u + 1) * (2 * u ^ (2 - 1) * bPoly u + u ^ 2 * (-2 * (u - 2) ^ 2 / u ^ 3)))
        = -(A2 * (bPoly u * (u ^ 2 * (u + 2)) - 2 * (u + 1) * (u - 2) ^ 2) * u ^ 2) / u ^ 3 := by
    field_simp
    ring
  have hbrack : (0 : ℝ) ≤ bPoly u * (u ^ 2 * (u + 2)) - 2 * (u + 1) * (u - 2) ^ 2 := by linarith
  have hA2pos : (0 : ℝ) < A2 := by linarith [A2_bounds.1]
  have hnonneg : 0 ≤ A2 * (bPoly u * (u ^ 2 * (u + 2)) - 2 * (u + 1) * (u - 2) ^ 2) * u ^ 2 := by
    have h2 : (0 : ℝ) ≤ u ^ 2 := sq_nonneg u
    exact mul_nonneg (mul_nonneg hA2pos.le hbrack) h2
  have hnum : (A2 * (u ^ 2 * bPoly u)
      - A2 * (u + 1) * (2 * u ^ (2 - 1) * bPoly u + u ^ 2 * (-2 * (u - 2) ^ 2 / u ^ 3))) ≤ 0 := by
    rw [hmul, div_eq_mul_inv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnonneg)
      (inv_nonneg.mpr (pow_nonneg (le_of_lt hu) 3))
  rw [div_eq_mul_inv]
  exact mul_nonpos_of_nonpos_of_nonneg hnum
    (inv_nonneg.mpr (sq_nonneg (u ^ 2 * bPoly u)))

set_option maxHeartbeats 800000 in
theorem integrand_deriv_nonpos_B {u : ℝ} (h1 : 3.6 < u) (h2 : u < 4) :
    deriv integrand u ≤ 0 := by
  have hu : (0 : ℝ) < u := by linarith
  have hb : (0.6 : ℝ) ≤ bPoly u := bPoly_ge_B h1.le h2.le
  have hbpos : (0 : ℝ) < bPoly u := by linarith
  rw [(integrand_hasDerivAt u hu hbpos).deriv]
  have hD : (0 : ℝ) < (u ^ 2 * bPoly u) ^ 2 := by positivity
  have hcrit : 2 * (u + 1) * (u - 2) ^ 2 ≤ bPoly u * (u ^ 2 * (u + 2)) := by
    have hb' : (0.6 : ℝ) * (u ^ 2 * (u + 2)) ≤ bPoly u * (u ^ 2 * (u + 2)) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    have hL : 2 * (u + 1) * (u - 2) ^ 2 ≤ (0.6 : ℝ) * (u ^ 2 * (u + 2)) := by
      nlinarith [h1, h2]
    linarith
  have hu3 : (0 : ℝ) < u ^ 3 := by positivity
  have hmul :
      (A2 * (u ^ 2 * bPoly u)
          - A2 * (u + 1) * (2 * u ^ (2 - 1) * bPoly u + u ^ 2 * (-2 * (u - 2) ^ 2 / u ^ 3)))
        = -(A2 * (bPoly u * (u ^ 2 * (u + 2)) - 2 * (u + 1) * (u - 2) ^ 2) * u ^ 2) / u ^ 3 := by
    field_simp
    ring
  have hbrack : (0 : ℝ) ≤ bPoly u * (u ^ 2 * (u + 2)) - 2 * (u + 1) * (u - 2) ^ 2 := by linarith
  have hA2pos : (0 : ℝ) < A2 := by linarith [A2_bounds.1]
  have hnonneg : 0 ≤ A2 * (bPoly u * (u ^ 2 * (u + 2)) - 2 * (u + 1) * (u - 2) ^ 2) * u ^ 2 := by
    have h2 : (0 : ℝ) ≤ u ^ 2 := sq_nonneg u
    exact mul_nonneg (mul_nonneg hA2pos.le hbrack) h2
  have hnum : (A2 * (u ^ 2 * bPoly u)
      - A2 * (u + 1) * (2 * u ^ (2 - 1) * bPoly u + u ^ 2 * (-2 * (u - 2) ^ 2 / u ^ 3))) ≤ 0 := by
    rw [hmul, div_eq_mul_inv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnonneg)
      (inv_nonneg.mpr (pow_nonneg (le_of_lt hu) 3))
  rw [div_eq_mul_inv]
  exact mul_nonpos_of_nonpos_of_nonneg hnum
    (inv_nonneg.mpr (sq_nonneg (u ^ 2 * bPoly u)))

set_option maxHeartbeats 800000 in
theorem integrand_antitoneOn_A : AntitoneOn integrand (Set.Icc (3.2664 : ℝ) 3.6) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (integrand_continuousOn.mono ?_) ?_ ?_
  · exact Set.Icc_subset_Icc le_rfl (by norm_num)
  · intro x hx
    rw [interior_Icc] at hx
    exact ((integrand_hasDerivAt x (by linarith [hx.1]) (by
      have h := bPoly_ge_A (le_of_lt hx.1) (le_of_lt hx.2)
      linarith))).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact integrand_deriv_nonpos_A hx.1 hx.2

set_option maxHeartbeats 800000 in
theorem integrand_antitoneOn_B : AntitoneOn integrand (Set.Icc (3.6 : ℝ) 4) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (integrand_continuousOn.mono ?_) ?_ ?_
  · exact Set.Icc_subset_Icc (by norm_num) le_rfl
  · intro x hx
    rw [interior_Icc] at hx
    exact ((integrand_hasDerivAt x (by linarith [hx.1]) (by
      have h := bPoly_ge_B (le_of_lt hx.1) (le_of_lt hx.2)
      linarith))).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact integrand_deriv_nonpos_B hx.1 hx.2

/-! ### 端点值 -/

set_option maxHeartbeats 800000 in
theorem integrand_at_32664 : integrand 3.2664 ≤ (10.75 : ℝ) := by
  have hb0 : (0 : ℝ) < bPoly 3.2664 := by
    linarith [bPoly_ge_A (le_refl (3.2664 : ℝ)) (by norm_num : (3.2664 : ℝ) ≤ 3.6)]
  have hD : (0 : ℝ) < (3.2664 : ℝ) ^ 2 * bPoly 3.2664 := by positivity
  unfold integrand
  rw [div_le_iff₀ hD]
  have hb : (0.944 : ℝ) ≤ bPoly 3.2664 := by
    have hlog : Real.log ((3.2664 : ℝ) / 2) ≤ (0.4906 : ℝ) := by
      have he : (3.2664 : ℝ) / 2 = 4083 / 2500 := by norm_num
      rw [he]
      exact le_of_lt log_16332_bounds.2
    have h := le_bPoly_of_log_le (s := (3.2664 : ℝ)) (L := 0.4906) hlog
    linarith [h]
  have hA := A2_bounds
  nlinarith [hb, hA.1, hA.2]

set_option maxHeartbeats 800000 in
theorem integrand_at_36_lo : (9.88 : ℝ) ≤ integrand 3.6 := by
  have hb0 : (0 : ℝ) < bPoly 3.6 := by
    linarith [bPoly_ge_A (by norm_num : (3.2664 : ℝ) ≤ 3.6) (le_refl (3.6 : ℝ))]
  have hD : (0 : ℝ) < (3.6 : ℝ) ^ 2 * bPoly 3.6 := by positivity
  unfold integrand
  rw [le_div_iff₀ hD]
  have hb : bPoly 3.6 ≤ (0.9115 : ℝ) := by
    have hlog : Real.log (9 / 5) ≤ Real.log ((3.6 : ℝ) / 2) := by
      have he : (3.6 : ℝ) / 2 = 9 / 5 := by norm_num
      rw [he]
    have h := bPoly_le_of_le_log (s := (3.6 : ℝ)) (L := Real.log (9 / 5)) hlog
    linarith [h, log_9_5_bounds.1]
  have hA := A2_bounds
  nlinarith [hb, hA.1]

set_option maxHeartbeats 800000 in
theorem integrand_at_36_hi : integrand 3.6 ≤ (9.90 : ℝ) := by
  have hb0 : (0 : ℝ) < bPoly 3.6 := by
    linarith [bPoly_ge_A (by norm_num : (3.2664 : ℝ) ≤ 3.6) (le_refl (3.6 : ℝ))]
  have hD : (0 : ℝ) < (3.6 : ℝ) ^ 2 * bPoly 3.6 := by positivity
  unfold integrand
  rw [div_le_iff₀ hD]
  have hb : (0.9105 : ℝ) ≤ bPoly 3.6 := by
    have hlog : Real.log ((3.6 : ℝ) / 2) ≤ (0.5879 : ℝ) := by
      have he : (3.6 : ℝ) / 2 = 9 / 5 := by norm_num
      rw [he]
      exact le_of_lt log_9_5_bounds.2
    have h := le_bPoly_of_log_le (s := (3.6 : ℝ)) (L := 0.5879) hlog
    linarith [h]
  have hA := A2_bounds
  nlinarith [hb, hA.2]

set_option maxHeartbeats 800000 in
theorem integrand_at_4 : (9.17 : ℝ) ≤ integrand 4 := by
  have hb0 : (0 : ℝ) < bPoly 4 := by
    linarith [bPoly_ge_B (by norm_num : (3.6 : ℝ) ≤ 4) (le_refl (4 : ℝ))]
  have hD : (0 : ℝ) < (4 : ℝ) ^ 2 * bPoly 4 := by positivity
  unfold integrand
  rw [le_div_iff₀ hD]
  have hb : bPoly 4 ≤ (0.8638 : ℝ) := by
    have hlog : Real.log 2 ≤ Real.log ((4 : ℝ) / 2) := by
      have he : (4 : ℝ) / 2 = 2 := by norm_num
      rw [he]
    have h := bPoly_le_of_le_log (s := (4 : ℝ)) (L := Real.log 2) hlog
    have hl := Real.log_two_gt_d9
    linarith [h, hl]
  have hA := A2_bounds
  nlinarith [hb, hA.1]

/-! ### 主定理：条件界（β₂ 是前件） -/

set_option maxHeartbeats 800000 in
theorem f2_five_bounds (β : ℝ) (hβ1 : 4.2664 < β) (hβ2 : β < 4.2665) :
    (0.539 : ℝ) < (2 / 25) * (∫ s in (β - 1)..4, integrand s) ∧
      (2 / 25) * (∫ s in (β - 1)..4, integrand s) < (0.631 : ℝ) := by
  have ha1 : (3.2664 : ℝ) < β - 1 := by linarith
  have ha2 : β - 1 < 3.2665 := by linarith
  have hiA : IntervalIntegrable integrand volume (β - 1) 3.6 :=
    ContinuousOn.intervalIntegrable_of_Icc (by linarith)
      (integrand_continuousOn.mono (Set.Icc_subset_Icc ha1.le (by norm_num)))
  have hiB : IntervalIntegrable integrand volume (3.6 : ℝ) 4 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
      (integrand_continuousOn.mono (Set.Icc_subset_Icc (by norm_num) le_rfl))
  have hAle : ∀ x ∈ Set.Icc (β - 1) 3.6, integrand x ≤ (10.75 : ℝ) := by
    intro x hx
    have hx1 : (3.2664 : ℝ) ≤ x := by linarith [hx.1]
    have hx2 : x ≤ 3.6 := hx.2
    calc integrand x ≤ integrand (3.2664 : ℝ) :=
          integrand_antitoneOn_A (Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)
            (Set.mem_Icc.mpr ⟨hx1, hx2⟩) hx1
      _ ≤ 10.75 := integrand_at_32664
  have hAge : ∀ x ∈ Set.Icc (β - 1) 3.6, (9.88 : ℝ) ≤ integrand x := by
    intro x hx
    have hx1 : (3.2664 : ℝ) ≤ x := by linarith [hx.1]
    have hx2 : x ≤ 3.6 := hx.2
    calc (9.88 : ℝ) ≤ integrand 3.6 := integrand_at_36_lo
      _ ≤ integrand x :=
        integrand_antitoneOn_A (Set.mem_Icc.mpr ⟨hx1, hx2⟩)
          (Set.mem_Icc.mpr ⟨by norm_num, le_rfl⟩) hx2
  have hBle : ∀ x ∈ Set.Icc (3.6 : ℝ) 4, integrand x ≤ (9.90 : ℝ) := by
    intro x hx
    calc integrand x ≤ integrand 3.6 :=
          integrand_antitoneOn_B (Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)
            (Set.mem_Icc.mpr ⟨hx.1, hx.2⟩) hx.1
      _ ≤ 9.90 := integrand_at_36_hi
  have hBge : ∀ x ∈ Set.Icc (3.6 : ℝ) 4, (9.17 : ℝ) ≤ integrand x := by
    intro x hx
    calc (9.17 : ℝ) ≤ integrand 4 := integrand_at_4
      _ ≤ integrand x :=
        integrand_antitoneOn_B (Set.mem_Icc.mpr ⟨hx.1, hx.2⟩)
          (Set.mem_Icc.mpr ⟨by norm_num, le_rfl⟩) hx.2
  have hAhi : (∫ s in (β - 1)..3.6, integrand s) ≤ 10.75 * 0.3336 := by
    have hmono : (∫ s in (β - 1)..3.6, integrand s) ≤ ∫ _ in (β - 1)..3.6, (10.75 : ℝ) :=
      integral_mono_on (by linarith) hiA intervalIntegrable_const hAle
    have hconst : (∫ _ in (β - 1)..3.6, (10.75 : ℝ)) = 10.75 * (3.6 - (β - 1)) := by
      rw [intervalIntegral.integral_const]
      ring
    have hlen : 3.6 - (β - 1) ≤ 0.3336 := by linarith
    nlinarith [hmono, hconst, hlen]
  have hAlo : 9.88 * 0.3335 ≤ (∫ s in (β - 1)..3.6, integrand s) := by
    have hmono : (∫ _ in (β - 1)..3.6, (9.88 : ℝ)) ≤ ∫ s in (β - 1)..3.6, integrand s :=
      integral_mono_on (by linarith) intervalIntegrable_const hiA hAge
    have hconst : (∫ _ in (β - 1)..3.6, (9.88 : ℝ)) = 9.88 * (3.6 - (β - 1)) := by
      rw [intervalIntegral.integral_const]
      ring
    have hlen : (0.3335 : ℝ) ≤ 3.6 - (β - 1) := by linarith
    nlinarith [hmono, hconst, hlen]
  have hBhi : (∫ s in (3.6)..4, integrand s) ≤ 9.90 * 0.4 := by
    have hmono : (∫ s in (3.6)..4, integrand s) ≤ ∫ _ in (3.6)..4, (9.90 : ℝ) :=
      integral_mono_on (by norm_num) hiB intervalIntegrable_const hBle
    have hconst : (∫ _ in (3.6)..4, (9.90 : ℝ)) = 9.90 * (4 - 3.6) := by
      rw [intervalIntegral.integral_const]
      ring
    nlinarith [hmono, hconst]
  have hBlo : 9.17 * 0.4 ≤ (∫ s in (3.6)..4, integrand s) := by
    have hmono : (∫ _ in (3.6)..4, (9.17 : ℝ)) ≤ ∫ s in (3.6)..4, integrand s :=
      integral_mono_on (by norm_num) intervalIntegrable_const hiB hBge
    have hconst : (∫ _ in (3.6)..4, (9.17 : ℝ)) = 9.17 * (4 - 3.6) := by
      rw [intervalIntegral.integral_const]
      ring
    nlinarith [hmono, hconst]
  have hsplit : (∫ s in (β - 1)..4, integrand s)
      = (∫ s in (β - 1)..3.6, integrand s) + (∫ s in (3.6)..4, integrand s) := by
    rw [integral_add_adjacent_intervals hiA hiB]
  have hAlo' : (3.2949 : ℝ) ≤ (∫ s in (β - 1)..3.6, integrand s) :=
    le_trans (by norm_num : (3.2949 : ℝ) ≤ 9.88 * 0.3335) hAlo
  have hBlo' : (3.668 : ℝ) ≤ (∫ s in (3.6)..4, integrand s) :=
    le_trans (by norm_num : (3.668 : ℝ) ≤ 9.17 * 0.4) hBlo
  have hAhi' : (∫ s in (β - 1)..3.6, integrand s) ≤ (3.587 : ℝ) :=
    le_trans hAhi (by norm_num : (10.75 * 0.3336 : ℝ) ≤ 3.587)
  have hBhi' : (∫ s in (3.6)..4, integrand s) ≤ (3.96 : ℝ) :=
    le_trans hBhi (by norm_num : (9.90 * 0.4 : ℝ) ≤ 3.96)
  have hIlo : (6.962 : ℝ) ≤ (∫ s in (β - 1)..4, integrand s) := by
    rw [hsplit]
    exact le_trans (by norm_num : (6.962 : ℝ) ≤ 3.2949 + 3.668) (add_le_add hAlo' hBlo')
  have hIhi : (∫ s in (β - 1)..4, integrand s) ≤ (7.547 : ℝ) := by
    rw [hsplit]
    exact le_trans (add_le_add hAhi' hBhi') (by norm_num : 3.587 + 3.96 ≤ (7.547 : ℝ))
  constructor
  · exact lt_of_lt_of_le (by norm_num : (0.539 : ℝ) < (2 / 25) * 6.962)
      (mul_le_mul_of_nonneg_left hIlo (by norm_num))
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hIhi (by norm_num))
      (by norm_num : (2 / 25) * 7.547 < (0.631 : ℝ))

end GoldbachCircleToolkit.BuchstabK2
