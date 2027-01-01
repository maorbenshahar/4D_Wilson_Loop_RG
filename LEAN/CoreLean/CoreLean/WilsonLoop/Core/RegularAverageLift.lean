module

public import CoreLean.WilsonLoop.Core.ChangeOfBaseLocalData
public import CoreLean.WilsonLoop.Core.RegularAverageSource
public import CoreLean.WilsonLoop.Core.RegularRealPoints
public import CoreLean.WilsonLoop.Core.StraightLiftGauge

/-!
# The averages of a regular gauge field: the transpose of the lift

The transpose `𝓛(U)ᵀ` of the torus lift maps the forms of run B, bounded on the interior bonds
of `X⁺`, to forms of run A bounded on the interior bonds of `X`, up to a factor `C`.

## Main statements

* `ChangeOfBase.exists_gauge_near_one_of_plaqBoundHS`: a gauge field with small plaquettes on a
  ball of sites is near `1` on the bonds of the ball in a unitary gauge (Core `lem:axial-box`).
* `IsLocalShift.torusLiftT_apply`: the transposed lift at a bond of run A.
* `IsRegularAverageSetting.norm_apply_le_supInteriorOn`: the bonds which the transposed lift
  reads at a site of `X` are interior bonds of `X⁺`.
* `exists_regularAverageLiftBounds`: numbers `C ≥ 1`, `c ∈ (0, 1]` with
  `RegularAverageLiftBounds`.

## Implementation notes

At a site `y` of `X` the gauge field is brought into the axial gauge of the ball of radius `5L`
about the fine site `Ly`, where it is near `1` (`exists_gauge_near_one_of_plaqBoundHS`). The
transposed lift at `y` reads the gauge field in this ball and the form within `9h + 3 < 6L` of
`Ly` (`MultiscaleAverages.exists_norm_straightLiftT_apply_le_of_gauge`). The ball lies in the
collar of `X` and hence in `X⁺`; the torus of run B is larger than the ball since `j ≥ 1`.

## References

Supplement `lem:regular-averages`(i) (the last bound), `def:regular-families`,
`lem:regular-real-points` (the local gauges), `lem:change-of-base`(iii) (the operators).
Core `lem:axial-box`, `prop:relative-average`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  LatticePaths BlockHolonomies Blocks

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace Lattices.SeqDom.IsLocalShift

variable {A : SeqDom} (s : A.IsLocalShift)

/-- The transposed lift at a bond of run A is the transpose of the straight lift at the
corresponding bond of the index `1` of run B. -/
theorem torusLiftT_apply (U : Config N (SequenceAverages.N0 s.fine))
    (p : Form1 N (SequenceAverages.N0 s.fine)) (μ : Fin 4) (x : Site (SequenceAverages.N0 A)) :
    s.torusLiftT U p μ x = straightLiftT (h := hS A) (m := A.mT) (k := A.k + 1) U
      (Nat.succ_pos A.k) ⊤ p μ (x.cast (nn_succ_succ (hS A) A.mT A.k 0).symm) :=
  Form1.cast_apply_eq (nn_succ_succ (hS A) A.mT A.k 0)
    (straightLiftT (h := hS A) (m := A.mT) (k := A.k + 1) U (Nat.succ_pos A.k) ⊤ p) μ x

end Lattices.SeqDom.IsLocalShift

namespace WilsonLoop

/-- **A gauge field with small plaquettes on a ball is near `1` in a unitary gauge** (Core
`lem:axial-box`, Supplement `lem:regular-real-points`, the local gauges): if `U` takes values in
`G` on the bonds of the ball of radius `w` about `y`, whose plaquettes are at most `α` in `|·|`,
with `√N (4w) α ≤ r_G`, there is a gauge transformation with values in `G` in which `U` is within
`(π/2) √N (4w) α` of `1` on these bonds. The ball must not wrap around the torus. -/
theorem ChangeOfBase.exists_gauge_near_one_of_plaqBoundHS (G : GaugeGroup N)
    (hG : IsClosed G.mats) :
    ∃ r : ℝ, 0 < r ∧ ∀ {n : ℕ} [NeZero n] (U : Config N n) (y : Site n) (w : ℕ), 2 * w + 2 ≤ n →
      (∀ b ∈ bondsIn (siteBox y w), U b.1 b.2 ∈ G.carrier) → ∀ {α : ℝ}, 0 ≤ α →
      PlaqBoundHS U (siteBox y w) α → Real.sqrt N * (4 * w) * α ≤ r →
      ∃ u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ z, u z ∈ G.carrier) ∧
        ∀ b ∈ bondsIn (siteBox y w), IsU (U.gauge u b.1 b.2) ∧
          ‖(U.gauge u b.1 b.2 : Mat) - 1‖ ≤ Real.pi / 2 * (Real.sqrt N * (4 * w) * α) := by
  obtain ⟨r, hr, H⟩ := ChangeOfBase.exists_localGauge_boxR G hG
  refine ⟨r, hr, fun {n} _ U y w hn hU α hα hP hrα ↦ ?_⟩
  have hbox := boxR_eq_siteBox y w
  have hU' (μ : Fin 4) (z : Site n) (hz : z ∈ boxR y (fun _ ↦ -(w : ℤ)) (fun _ ↦ (w : ℤ)))
      (hz' : z + unit n μ ∈ boxR y (fun _ ↦ -(w : ℤ)) (fun _ ↦ (w : ℤ))) : U μ z ∈ G.carrier := by
    rw [hbox] at hz hz'
    exact hU (μ, z) (mem_bondsIn.2 ⟨hz, hz'⟩)
  obtain ⟨u, B, hu, hB⟩ := H U y w (by positivity) (by exact_mod_cast hn) hU' α 1 1 hα one_pos
    zero_le_one (fun μ ν x hx ↦ hP μ ν x (by rwa [hbox] at hx)) (by exact_mod_cast hrα)
  refine ⟨u, hu, fun b hb ↦ ?_⟩
  obtain ⟨hz, hz'⟩ := mem_bondsIn.1 hb
  obtain ⟨hm, hle, he⟩ := hB b.1 b.2 (by rw [hbox]; exact hz) (by rw [hbox]; exact hz')
  rw [he, Complex.ofReal_one, mul_one]
  have hG1 := hm.2 1
  rw [Complex.ofReal_one, mul_one] at hG1
  refine ⟨G.unitary _ hG1, (norm_expU_I_smul_sub_one_le hm.1).trans ?_⟩
  simpa using hle

variable {A : SeqDom} {s : A.IsLocalShift} {j : ℕ} {X : Set (Tor (ellT A.L A.mT))}

local notation "Coarse" => nn (hS A) A.mT (A.k + 1) 1
local notation "liftSite" => up (hS A) A.mT (A.k + 1) 0

/-- The sites within `6L` of the fine site of a site of `X` are sites of `X⁺`. -/
theorem mem_fineSet_plusDomain_of_dinf_up_le {y : Site Coarse} (hy : y ∈ coarseSites A X)
    {x : Site (SequenceAverages.N0 s.fine)} (hx : dinf x (liftSite y) ≤ 6 * (2 * hS A + 1)) :
    x ∈ fineSet s.fine (plusDomain A X) :=
  plusCollar_subset (mem_plusCollar_of_dinf_up_le hy hx)

/-- The forms which the transposed lift reads at a site of `X`, within `9h + 3` of its fine
site, are read at interior bonds of `X⁺`. -/
theorem norm_le_supInteriorOn_of_dinf_up_le {y : Site Coarse} (hy : y ∈ coarseSites A X)
    (p : Form1 N (SequenceAverages.N0 s.fine)) (κ : Fin 4) {x : Site (SequenceAverages.N0 s.fine)}
    (hx : dinf x (liftSite y) ≤ 9 * hS A + 3) :
    ‖p κ x‖ ≤ supInteriorOn s.fine (plusDomain A X) p := by
  have hb : IsInteriorBond s.fine (fineSet s.fine (plusDomain A X)) κ x :=
    isInteriorBond_of_near_two (S := s.fine) (fun z hz ↦ mem_fineSet_plusDomain_of_dinf_up_le hy
      ((dinf_triangle z x _).trans (by omega))) κ
  exact le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 s.fine) ↦
    IsInteriorBond s.fine (fineSet s.fine (plusDomain A X)) q.1 q.2)
    (f := fun q ↦ ‖p q.1 q.2‖) (a := (κ, x)) hb

namespace IsRegularAverageSetting

variable {U : Config N (SequenceAverages.N0 s.fine)} {αr : ℝ}

/-- The torus of run B holds the ball of radius `5L` about a site: `2 · 5L + 2 ≤ n` since
`4L^{j+1} < n` with `j ≥ 1`. -/
theorem ten_mul_add_two_le (h : IsRegularAverageSetting G s j X U αr) :
    2 * (5 * (2 * hS A + 1)) + 2 ≤ SequenceAverages.N0 s.fine := by
  have hlt : 4 * s.fine.L ^ (j + 1) < SequenceAverages.N0 s.fine :=
    (IsLocalShift.four_mul_pow_lt_coarse (A := s.fine) (Nat.succ_le_succ h.le_k)).trans_eq
      (nn_succ_succ (hS s.fine) s.fine.mT s.fine.k 0)
  have hL : s.fine.L = 2 * hS A + 1 := L_eq A
  have hpow : s.fine.L ^ 2 ≤ s.fine.L ^ (j + 1) :=
    Nat.pow_le_pow_right s.fine.Lpos (by have := h.one_le; omega)
  have h₁ : 1 ≤ hS A := by have := A.three_le_L; have := L_eq A; omega
  rw [hL] at hpow hlt
  nlinarith

end IsRegularAverageSetting

/-- **Supplement `lem:regular-averages`(i), the last bound**: the numbers `C ≥ 1`, `c ∈ (0, 1]`
exist, depending on `L` and `G` only. -/
theorem exists_regularAverageLiftBounds [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ C c : ℝ, 1 ≤ C ∧ c ∈ Ioc (0 : ℝ) 1 ∧ RegularAverageLiftBounds G L C c := by
  obtain ⟨r, hr, Hg⟩ := ChangeOfBase.exists_gauge_near_one_of_plaqBoundHS G G.isClosed_mats
  obtain ⟨c₁, K, hc₁, hK, Hl⟩ := exists_norm_straightLiftT_apply_le_of_gauge N ((L - 1) / 2)
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  -- the ball of radius `w = 5L` about a fine site, and `√N (4w)`
  set d : ℝ := Real.sqrt N * (4 * ((5 * (2 * ((L - 1) / 2) + 1) : ℕ) : ℝ))
  have hd₀ : 0 < d := by positivity
  refine ⟨max 1 K, min 1 (min (r / d) (c₁ / (Real.pi / 2 * d))), le_max_left _ _,
    ⟨by positivity, min_le_left _ _⟩, ?_⟩
  rintro A s rfl j X U αr h hαc p
  rw [show (A.L - 1) / 2 = hS A from rfl] at Hl
  have hM : 0 ≤ supInteriorOn s.fine (plusDomain A X) p := supOn_nonneg fun _ ↦ norm_nonneg _
  refine (supOn_le_iff (by positivity)).2 fun ⟨μ, x⟩ hx ↦ ?_
  set y : Site (nn (hS A) A.mT (A.k + 1) 1) := x.cast (nn_succ_succ (hS A) A.mT A.k 0).symm
  have hy : y ∈ coarseSites A X := mem_coarseSites.2 (by rw [Site.cast_cast_symm]; exact hx.1.1)
  -- the plaquettes of `U` in steps of the lattice, `α = α_r / L^{2(j+1)} ≤ α_r`
  set α : ℝ := αr / ((A.L : ℝ) ^ (j + 1)) ^ 2
  have hα : 0 ≤ α := by have := h.nonneg; positivity
  have hαle : α ≤ αr := div_le_self h.nonneg (one_le_pow₀ (one_le_pow₀ (by exact_mod_cast A.Lpos)))
  have hαc' : α ≤ min (r / d) (c₁ / (Real.pi / 2 * d)) :=
    hαle.trans (hαc.trans (min_le_right _ _))
  have hball {z : Site (SequenceAverages.N0 s.fine)}
      (hz : z ∈ siteBox (up (hS A) A.mT (A.k + 1) 0 y) (5 * (2 * hS A + 1))) :
      z ∈ fineSet s.fine (plusDomain A X) :=
    mem_fineSet_plusDomain_of_dinf_up_le (s := s) hy ((mem_siteBox.1 hz).trans (by omega))
  obtain ⟨u, hu, hnear⟩ := Hg U (up (hS A) A.mT (A.k + 1) 0 y) (5 * (2 * hS A + 1))
    h.ten_mul_add_two_le
    (fun b hb ↦ h.mem_carrier b.1 b.2 ⟨hball (mem_bondsIn.1 hb).1, hball (mem_bondsIn.1 hb).2⟩)
    hα (h.plaqBoundHS.mono (fun _ hz ↦ hball hz) le_rfl)
    ((le_div_iff₀' hd₀).1 (hαc'.trans (min_le_left _ _)))
  have hc₁' : Real.pi / 2 * (Real.sqrt N * (4 * ((5 * (2 * hS A + 1) : ℕ) : ℝ)) * α) ≤ c₁ := by
    rw [← mul_assoc]
    exact (le_div_iff₀' (by positivity)).1 (hαc'.trans (min_le_right _ _))
  -- the transposed lift at `x` is the straight one at `y`, bounded in the local gauge
  have hlift := Hl (m := A.mT) (k := A.k + 1) (j := 0) (V := U) (g := p) (Nat.succ_pos A.k)
      (SequenceAverages.four_mul_hS_add_four_le_nn s.fine A.k.succ_pos) y
      (fun z ↦ G.unitary _ (hu z)) (by positivity) hc₁' hnear hM
      (fun κ x hx ↦ norm_le_supInteriorOn_of_dinf_up_le hy p κ hx) μ
  have e : ‖s.torusLiftT U p μ x‖ = ‖straightLiftT (h := hS A) (m := A.mT) (k := A.k + 1) U
      (Nat.succ_pos A.k) ⊤ p μ y‖ := congrArg norm (IsLocalShift.torusLiftT_apply s U p μ x)
  exact e.trans_le (hlift.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hM))

end WilsonLoop

end CoreLean
