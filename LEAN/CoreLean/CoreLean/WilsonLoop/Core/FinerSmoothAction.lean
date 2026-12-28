module

public import CoreLean.WilsonLoop.Core.ActionFamily
public import CoreLean.WilsonLoop.Core.Label
public import CoreLean.WilsonLoop.Core.SmoothPair
public import CoreLean.WilsonLoop.Lattice.TrivialPlaquettes
public import CoreLean.SS1

/-!
# A single counterterm at a smooth pair

## Main statements

* `IsSmoothPairRep.norm_plaq_le` bounds the plaquettes of the transformed configuration.
* `IsSmoothPairRep.norm_counterterm_le` bounds the action with weight `φ_j h_z`.

## Implementation notes

Use `cor:moved-plaquette` in the unit `b a_i`, with `b = max h (1/512)` and
`h = a_j / a_i`. This unit is at least `a_j` and the field size in it is at most
`1/512`. Only (S1) of the smooth pair is needed.

## References

Core `def:smooth-pair`, `eq:base-point-partition`, `prop:lower-scale-chain`,
"The second family".
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {Q : Finset (Site S.size)}
  {j i : ℕ} {β h t β' : ℝ} {q : PairOn N Q} {u : Site S.size → G.carrier}
  {A : Form1 N S.size} {F : SecondEntryForms N S.size}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace IsSmoothPairRep

/-- (S1) in units `b a_i`, for a plaquette of Core `prop:lower-scale-chain`. -/
private theorem plaq_unit (H : IsSmoothPairRep j β h t β' q u A F)
    (he : S.spacing j = h * S.spacing i) (hp : 0 < h) (ht : 0 ≤ t)
    {b : ℝ} (hb : h ≤ b) (hb₁ : b ≤ 1) (hs : b * t ≤ 1 / 512)
    {μ ν : Fin 4} {x : Site S.size} (hx : plaqCorners x μ ν ⊆ Q) :
    ‖((plaq (expMul (S.spacing 0) A 1) μ ν x : (Mat)ˣ) : Mat) - 1‖ ≤
      10 * (b * t) * (S.spacing 0 / (b * S.spacing i)) ^ 2 := by
  have hb₀ := hp.trans_le hb
  have hi := S.spacing_pos i
  have ha : S.spacing 0 ≤ b * S.spacing i := by
    refine (S.spacing_monotone (Nat.zero_le j)).trans ?_
    rw [he]
    exact mul_le_mul_of_nonneg_right hb hi.le
  have hA (σ : Fin 4) (y : Site S.size) (hy : (σ, y) ∈ bondsIn Q) :
      b * S.spacing i * ‖A σ y‖ ≤ b * t := by
    have H' : S.spacing i * ‖A σ y‖ ≤ t := by
      apply (mul_le_mul_iff_right₀ hp).1
      rw [← mul_assoc, ← he]
      exact H.norm_A_le (σ, y) hy
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left H' hb₀.le
  have hd (σ τ : Fin 4) (hy : plaqCorners x σ τ ⊆ Q) :
      (b * S.spacing i) ^ 2 *
        ‖MovedPlaquette.Dcov 1 A (S.spacing 0) σ τ x‖ ≤ 2 * (b * t) := by
    have H' : S.spacing i ^ 2 * ‖MovedPlaquette.Dcov 1 A (S.spacing 0) σ τ x‖ ≤ t := by
      apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hp)).1
      rw [← mul_assoc, ← mul_pow, ← he]
      exact H.norm_grad_le x σ τ hy
    rw [mul_pow, mul_assoc]
    refine (mul_le_mul_of_nonneg_left H' (sq_nonneg b)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) ht
  have had (Z : Mat) : ‖Ad 1 Z‖ ≤ 2 * ‖Z‖ := by
    rw [Ad_one]
    linarith [norm_nonneg Z]
  have hy : plaqCorners x ν μ ⊆ Q := by rwa [plaqCorners_comm]
  have h₁ (σ τ : Fin 4) (hz : plaqCorners x σ τ ⊆ Q) :=
    hA σ x (mem_bondsIn.2 ⟨hz (mem_plaqCorners_self _ _ _), hz (by simp [plaqCorners])⟩)
  have h₂ (σ τ : Fin 4) (hz : plaqCorners x σ τ ⊆ Q) :=
    hA τ (x + unit _ σ) (mem_bondsIn.2
      ⟨hz (by simp [plaqCorners]), hz (by simp [plaqCorners])⟩)
  have hm := (MovedPlaquette.moved_plaquette_cfg (NeZero.pos N) 1 A μ ν x
    (S.spacing_pos 0) ha (le_refl 0) (mul_nonneg hb₀.le ht) (fun _ ↦ had _) (fun _ ↦ had _)
    (by rw [plaq_one, Units.val_one, sub_self, SupportCont.hs_zero, zero_mul])
    (h₁ _ _ hx) (h₂ _ _ hx) (h₂ _ _ hy) (h₁ _ _ hy) (hd _ _ hx) (hd _ _ hy)
    (by norm_num) hs).2
  rw [DirectAction.move_eq_expMul, plaq_one, Units.val_one] at hm
  exact hm

/-- The plaquettes near `z` in "The second family" of Core `prop:lower-scale-chain`.
The coefficient `ε` in the unit `a_j` is at most both `1/2` and `5120 h² t`. -/
theorem norm_plaq_le (H : IsSmoothPairRep j β h t β' q u A F)
    (hji : j ≤ i) (he : h = S.spacing j / S.spacing i)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : h * t ≤ 1 / 2048) :
    ∃ ε : ℝ, 0 ≤ ε ∧ ε ≤ 1 / 2 ∧ ε ≤ 5120 * h ^ 2 * t ∧
      ∀ (μ ν : Fin 4) (x : Site S.size), plaqCorners x μ ν ⊆ Q →
        ‖((plaq (expMul (S.spacing 0) A 1) μ ν x : (Mat)ˣ) : Mat) - 1‖ ≤
          ε / ((S.L : ℝ) ^ j) ^ 2 := by
  have hi := S.spacing_pos i
  have hj := S.spacing_pos j
  have hp : 0 < h := he.symm ▸ div_pos hj hi
  have hh : h ≤ 1 := he.trans_le ((div_le_one hi).2 (S.spacing_monotone hji))
  have he' := (div_eq_iff hi.ne').1 he.symm
  let b := max h (1 / 512)
  have hb : h ≤ b := le_max_left _ _
  have hb₀ := hp.trans_le hb
  have hb₁ : b ≤ 1 := max_le hh (by norm_num)
  have hb₂ : 1 / 512 ≤ b := le_max_right _ _
  have ht₀ := ht.1
  have hbt : b * t ≤ 1 / 512 := by
    unfold b
    rw [max_mul_of_nonneg _ _ ht₀]
    exact max_le (hs.trans (by norm_num)) (by linarith only [ht.2])
  refine ⟨10 * (h * t) * (h / b), by positivity, ?_, ?_, ?_⟩
  · exact (mul_le_of_le_one_right (by positivity) ((div_le_one hb₀).2 hb)).trans
      (by linarith only [hs])
  · rw [← mul_div_assoc, div_le_iff₀ hb₀]
    linarith only [mul_le_mul_of_nonneg_left hb₂ (by positivity : 0 ≤ 5120 * h ^ 2 * t)]
  · intro μ ν x hx
    refine (H.plaq_unit he' hp ht₀ hb hb₁ hbt hx).trans_eq ?_
    have heq : (S.spacing 0 / (b * S.spacing i)) ^ 2 =
        (h / b) ^ 2 * (S.spacing 0 / S.spacing j) ^ 2 := by
      rw [he']
      field_simp
    rw [heq, S.spacing_zero_div_sq_eq_inv, pow_right_comm]
    have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.L_pos
    field_simp

/-- **Core `prop:lower-scale-chain`, "The second family".** A single term
`-βᶜ A(φ h_z, ·)` on a smooth cube containing the plaquettes near `z`. -/
theorem norm_counterterm_le (H : IsSmoothPairRep j β h t β' q u A F)
    (hji : j ≤ i) (he : h = S.spacing j / S.spacing i)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : h * t ≤ 1 / 2048)
    {hj : j ≤ S.k} {z : (S.cells j hj).Idx} {φ : Site S.size → ℝ}
    (hφ : ∀ x, |φ x| ≤ 1)
    (hQ : ∀ x, (S.cells j hj).hat z x ≠ 0 → ∀ μ ν : Fin 4, μ < ν → plaqCorners x μ ν ⊆ Q)
    (c : ℂ) :
    ‖-c * weightedAction (φ * (S.cells j hj).hat z) q.toConfig‖ ≤
      (96 * 5120 ^ 2) * ‖c‖ * h ^ 4 * t ^ 2 := by
  have hw : ∀ x, (φ * (S.cells j hj).hat z) x ≠ 0 →
      ∀ μ ν : Fin 4, μ < ν → plaqCorners x μ ν ⊆ Q := fun x hx ↦
    hQ x (right_ne_zero_of_mul (show φ x * (S.cells j hj).hat z x ≠ 0 from hx))
  have hu : EqOnBondsIn Q (q.gauge fun y ↦ u y).toConfig (expMul (S.spacing 0) A 1) := by
    intro b hb
    rw [PairOn.toConfig_of_mem _ hb, H.U_eq, expMul, Pi.one_apply, Pi.one_apply, mul_one]
  obtain ⟨ε, hε, hε₁, hε₂, hpl⟩ := H.norm_plaq_le hji he ht hs
  rw [← PairOn.weightedAction_toConfig_gauge hw q (fun y ↦ u y),
    weightedAction_congr_of_bondsIn hu hw, norm_mul, norm_neg]
  have ha := norm_weightedAction_mul_hat_le (c := S.cells j hj) (z := z)
    (U := expMul (S.spacing 0) A 1) hφ hε₁ (fun x hx μ ν hμν ↦ by
      rw [S.cells_side, Nat.cast_pow]
      exact hpl μ ν x (hw x hx μ ν hμν))
  refine (mul_le_mul_of_nonneg_left (ha.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε hε₂ 2) (by norm_num)))
    (norm_nonneg c)).trans_eq ?_
  ring

end IsSmoothPairRep

/-- Core `prop:lower-scale-chain` with the cutoff of `def:density` and the real
coefficient `βᶜ_j`. The cube need only contain the cell of `z` and its neighbours. -/
theorem Label.IsCutoff.norm_counterterm_le {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {hj : j ≤ C.k} {φ : Site C.size → ℝ} (hφ : ℓ.IsCutoff j hj φ)
    {Y : Finset (Site C.size)} {p : PairOn N Y} {v : Site C.size → G.carrier}
    {B : Form1 N C.size} {E : SecondEntryForms N C.size}
    (H : IsSmoothPairRep j β h t β' p v B E)
    (hji : j ≤ i) (he : h = C.spacing j / C.spacing i)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : h * t ≤ 1 / 2048)
    {z : (C.cells j hj).Idx}
    (hY : (C.pi j hj).unionSites
      (Cubes.enlarge {(C.pi j hj).cubeOf ((C.cells j hj).centre z)}) ⊆ Y)
    (c : ℝ) :
    ‖-(c : ℂ) * weightedAction (φ * (C.cells j hj).hat z) p.toConfig‖ ≤
      (96 * 5120 ^ 2) * |c| * h ^ 4 * t ^ 2 := by
  have hside := Nat.le_of_dvd (C.pi j hj).side_pos (C.cells_side_dvd_pi hj)
  have hw (x) : |φ x| ≤ 1 := (abs_of_nonneg (hφ.nonneg x)).trans_le (hφ.le_one x)
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    H.norm_counterterm_le hji he ht hs (hj := hj) (z := z) hw
      (fun _ hx _ _ hμν ↦ Finset.Subset.trans
        (CubeGrid.plaqCorners_subset_of_hat_ne_zero hside hx hμν) hY) (c : ℂ)

end CoreLean.WilsonLoop

end
