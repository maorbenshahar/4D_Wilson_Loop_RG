module

public import CoreLean.WilsonLoop.Core.ChangeOfBaseDefectSplit
import CoreLean.DA4
import CoreLean.WilsonLoop.Core.AxialLift
import CoreLean.WilsonLoop.Core.ChangeOfBaseCommutator
import CoreLean.WilsonLoop.Core.ChangeOfBaseLocalData
import CoreLean.WilsonLoop.Core.CurrentDataOscillation
import CoreLean.WilsonLoop.Core.PlaquetteBound
import CoreLean.WilsonLoop.Core.ProductForm
import CoreLean.WilsonLoop.Core.StraightLiftComplement
import CoreLean.WilsonLoop.Core.StraightLiftLocalBounds
import CoreLean.WilsonLoop.Core.StraightLiftLocality
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.Commutator
import CoreLean.WilsonLoop.Lattice.GaugeTransformMem

/-!
# The third form in the change of base

## Main definitions

`transportChange` combines the changes of the two covariant differences.
`currentCentre` freezes the signed commutators at one site, in one gauge.

## Main statements

`Data.norm_adF1_sub_centre_le` gives the linear oscillation bound for the move.
`Data.norm_adFields_sub_centre_le` bounds the three fields and their differences from the centre.
`Data.norm_fineChange_sub_le` estimates the fine input throughout the support of the lift.
`exists_norm_defect_p_le` compares the currents using the open coarse estimate
`exists_norm_coarseChange_sub_le`.

## Implementation notes

We set the gauged links to the identity outside the box to apply covariance of the lift.
The oscillation is summed one bond at a time, with a constant depending on the block size.

## References

Supplement `lem:change-of-base`(iii), `eq:change-of-base-commutator`, `lem:form-lift`(iv).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator Pointwise
open Finset Complex

namespace CoreLean.WilsonLoop.ChangeOfBase

open LatticePaths LatticeKappa Transports BlockHolonomies BlockPaths Blocks
open MultiscaleAverages RelativeAverage SpaceStability

variable {N n : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The two changes of transport added together (Supplement `lem:change-of-base`(iii)). -/
def transportChange (a : ℂ) (U W : Config N n) (K : Form2 N n) (ψ : Form0 N n) : Form1 N n :=
  (Ds2 a U K - Ds2 a W K) + (D0 a U ψ - D0 a W ψ)

/-- The common centre of the two lattices in Supplement `lem:change-of-base`(iii).
The backward links give the positive sign, the forward link the negative sign. -/
def currentCentre (A : Form1 N n) (K : Form2 N n) (ψ : Form0 N n) (o : Site n) (μ : Fin 4) :
    Matrix (Fin N) (Fin N) ℂ :=
  I • ∑ ν ∈ univ.erase μ, (A ν o * K ν μ o - K ν μ o * A ν o) -
    I • (A μ o * ψ o - ψ o * A μ o)

/-- The covariance of both terms of Supplement `eq:change-of-base-commutator`. -/
theorem transportChange_gauge [NeZero n] (a : ℂ) (U W : Config N n) (K : Form2 N n) (ψ : Form0 N n)
    (u : Site n → GLN) :
    transportChange a (U.gauge u) (W.gauge u) (AdF2 u K) (AdF0 u ψ) =
      AdF1 u (transportChange a U W K ψ) := by
  unfold transportChange
  rw [Ds2_gauge, Ds2_gauge, D0_gauge, D0_gauge]
  funext μ x
  simp only [Pi.add_apply, Pi.sub_apply, AdF1, Ad_add, Ad_sub]

/-- The transposed lift on a single bond commutes with a change of gauge when the transformed
links are small on its box (Supplement `lem:form-lift`(iv), `lem:change-of-base`(iii)). -/
theorem straightLiftT_gauge_of_near [NeZero N] {h m k j : ℕ} (hj : j < k)
    (hn : 4 * h + 4 ≤ nn h m k j) {W : Config N (nn h m k j)}
    {u : Site (nn h m k j) → GLN} (hu : ∀ x, IsU (u x))
    (y : Site (nn h m k (j + 1))) {a : ℝ} (ha : 0 ≤ a)
    (hs : 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * (4 * a) ≤ 1)
    (hW : ∀ b ∈ bondsIn (siteBox (up h m k j y) (5 * (2 * h + 1))),
      IsU (W.gauge u b.1 b.2) ∧ ‖(W.gauge u b.1 b.2 : Mat) - 1‖ ≤ a)
    (g : Form1 N (nn h m k j)) (μ : Fin 4) :
    straightLiftT (W.gauge u) hj ⊤ (AdF1 u g) μ y =
      Ad (u (up h m k j y)) (straightLiftT W hj ⊤ g μ y) := by
  let X := siteBox (up h m k j y) (5 * (2 * h + 1))
  let V := (W.gauge u).restrictOn X
  have hpair : IsNearOnePair V V a 0 :=
    .restrictOn ha le_rfl fun b hb ↦
      ⟨(hW b hb).1, (hW b hb).1, (hW b hb).2, (hW b hb).2, by simp⟩
  have hp (S : Set (Site (nn h m k j))) : PlaqBoundHS V S (4 * a) := by
    intro κ ν z _
    refine (hs_le_opNorm (NeZero.pos N) _).trans ?_
    have he := norm_hol_sub_hol_le_of_isGaugeField hpair.gauge
      (V' := 1) (fun _ _ ↦ IsU.one) hpair.near (plaqPath κ ν z)
    rw [Config.hol_one] at he
    simpa [plaq, plaqPath] using he
  let v := fun z ↦ (u z)⁻¹
  have he : EqOnBondsIn X (V.gauge v) W := by
    intro b hb
    conv_rhs => rw [← RelativeAverage.gauge_gauge_inv W u]
    exact congrArg (fun g ↦ v b.2 * g * (v (b.2 + unit _ b.1))⁻¹)
      ((W.gauge u).eqOnBondsIn_restrictOn X b hb)
  rw [← straightLiftT_congr_config hj hn y ((W.gauge u).eqOnBondsIn_restrictOn X) μ,
    ← straightLiftT_congr_config hj hn y he μ]
  have hcov := stepTranspose_gauge (((2 * h + 1 : ℕ) : ℂ)⁻¹) (straightLift V hj ⊤)
    (straightLift (V.gauge v) hj ⊤) (v ∘ up h m k j) v
    (straightLift_gauge V hj ⊤ v hn (fun z ↦ (hu z).inv) fun _ _ _ ↦
      ⟨goodAt_of_plaqBoundHS hpair.gauge (hp _) hs,
        goodAt_of_plaqBoundHS hpair.gauge (hp _) hs,
        loopsGood_of_plaqBoundHS hpair.gauge (hp _) (by linarith)⟩) (AdF1 u g)
  have hinv : AdF1 v (AdF1 u g) = g := funext fun _ ↦ funext fun _ ↦ Ad_inv_Ad _ _
  rw [hinv] at hcov
  unfold straightLiftT
  rw [hcov, AdF1, Function.comp_apply]
  dsimp only [v]
  rw [← Ad_mul, mul_inv_cancel, Ad_one]

/-- Oscillation in the local gauge of Supplement `lem:change-of-base`(iii), from a bound
on the transported change at each bond and a bound on the links in that gauge. -/
theorem norm_Ad_sub_of_bonds [NeZero n] {o x : Site n} {R : ℕ} {U : Config N n}
    {u : Site n → GLN} (hu : ∀ z, IsU (u z)) {t M : ℝ} (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hb : ∀ b ∈ bondsIn (siteBox o R),
      IsU (U.gauge u b.1 b.2) ∧ ‖(U.gauge u b.1 b.2 : Mat) - 1‖ ≤ t)
    {f : Form0 N n} (hf : ∀ z ∈ siteBox o R, ‖f z‖ ≤ M)
    (hd : ∀ b ∈ bondsIn (siteBox o R),
      ‖Ad (U b.1 b.2) (f (b.2 + unit _ b.1)) - f b.2‖ ≤ t * M)
    (hx : x ∈ siteBox o R) :
    ‖Ad (u x) (f x) - Ad (u o) (f o)‖ ≤ 12 * R * t * M := by
  have step (κ z) (hz : z ∈ (siteBox o R : Set (Site n)))
      (hz' : z + unit _ κ ∈ (siteBox o R : Set (Site n))) :
      ‖Ad (u (z + unit _ κ)) (f (z + unit _ κ)) - Ad (u z) (f z)‖ ≤ 3 * t * M := by
    have hm : (κ, z) ∈ bondsIn (siteBox o R) := mem_bondsIn.2 ⟨hz, hz'⟩
    obtain ⟨hU, hnear⟩ := hb _ hm
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (Ad (U.gauge u κ z) (Ad (u (z + unit _ κ)) (f (z + unit _ κ)))) _).trans ?_
    refine (add_le_add (b := 2 * t * M) (d := t * M) ?_ ?_).trans_eq (by ring)
    · rw [norm_sub_rev]
      refine (norm_Ad_sub_le_of_isU hU _).trans ?_
      rw [SupportCont.opNorm_Ad_unitary (hu _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hnear zero_le_two) (hf _ hz')
        (norm_nonneg _) (by positivity)
    · rw [Config.gauge, Ad_gauge, ← Ad_sub, SupportCont.opNorm_Ad_unitary (hu _)]
      exact hd (κ, z) hm
  obtain ⟨γ, hγ⟩ := exists_shortest o x
  have hx' := mem_siteBox.1 hx
  have h := norm_pend_sub_le (f := fun z ↦ Ad (u z) (f z)) step γ o hγ.1 fun b h ↦
    ⟨mem_siteBox.2 ((hγ.dinf_le h).1.trans hx'), mem_siteBox.2 ((hγ.dinf_le h).2.trans hx')⟩
  rw [hγ.2.1, hγ.2.2] at h
  have hl : (d1 o x : ℝ) ≤ 4 * R := by
    rw [dinf_comm] at hx'
    exact_mod_cast (d1_le_four_dinf o x).trans (Nat.mul_le_mul_left 4 hx')
  exact h.trans ((mul_le_mul_of_nonneg_right hl
    (show 0 ≤ 3 * t * M by positivity)).trans_eq (by ring))

/-- One fine step of a component of either form in Supplement `lem:change-of-base`(iii).
Increasing the radius by three covers the box of the two cells. -/
theorem norm_Ad_sub_le_of_holder [NeZero n] {o : Site n} {R s : ℕ} {U : Config N n}
    {X : Finset (Site n)} {ι : Type*} {cell : ι → Set (Fin 4 → ℤ)} {f : ι → Form0 N n} {P β : ℝ}
    (h : HolderBoundOn U X X s cell f P β) (hn : 2 < n) (hs : 1 ≤ s)
    (hX : siteBox o (R + 3) ⊆ X) (i : ι) (hi : ∀ p ∈ cell i, ∀ ν, p ν ∈ Set.Icc 0 2)
    (b : Fin 4 × Site n) (hb : b ∈ bondsIn (siteBox o R)) :
    ‖Ad (U b.1 b.2) (f i (b.2 + unit _ b.1)) - f i b.2‖ ≤ P * (1 / s : ℝ) ^ β := by
  obtain ⟨hz, hz'⟩ := mem_bondsIn.1 hb
  have ht := (siteBox_mono o (show R ≤ R + 3 by omega)).trans hX
  refine h.norm_Ad_val_sub_le_mul_rpow hs hn i ⟨b.2, b.1, true⟩ (ht hz) (ht hz') fun w hw ↦ ?_
  have he : dinf (ofs b.2 w) b.2 ≤ dinf (b.2 + unit n b.1) b.2 + 2 :=
    mem_siteBox.1 (ofs_mem_siteBox_of_mem_boxHull hi hw)
  change ofs b.2 w ∈ X
  exact hX (mem_siteBox.2 ((dinf_triangle _ b.2 _).trans (by
    have := mem_siteBox.1 hz
    have := dinf_add_unit b.2 b.1
    omega)))

/-- The signed commutator at the centre has size at most eight products of suprema
(Supplement `eq:change-of-base-commutator`). -/
theorem norm_currentCentre_le {A : Form1 N n} {K : Form2 N n} {ψ : Form0 N n} {o : Site n}
    {M P : ℝ} (hA : ∀ ν, ‖A ν o‖ ≤ M) (μ : Fin 4) (hK : ∀ ν ≠ μ, ‖K ν μ o‖ ≤ P)
    (hψ : ‖ψ o‖ ≤ P) : ‖currentCentre A K ψ o μ‖ ≤ 8 * M * P := by
  have hM := (norm_nonneg _).trans (hA μ)
  have key (ν) (Z : Mat) (hZ : ‖Z‖ ≤ P) :
      ‖A ν o * Z - Z * A ν o‖ ≤ 2 * (M * P) :=
    (norm_commutator_le _ _).trans (by gcongr; exact hA ν)
  unfold currentCentre
  refine (norm_sub_le _ _).trans ?_
  rw [norm_I_smul, norm_I_smul]
  refine (add_le_add ((norm_sum_le _ _).trans
    (sum_le_card_nsmul _ _ (2 * (M * P)) fun ν hν ↦ key ν _ (hK ν (ne_of_mem_erase hν))))
      (key μ _ hψ)).trans_eq ?_
  rw [card_erase_of_mem (mem_univ μ), card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

/-- Both Taylor errors with the entries frozen at `o` (Supplement
`eq:change-of-base-commutator`). Here `t` bounds the links' distances to one and the
dimensionless size of the move, and `H t` bounds the relative oscillations. -/
theorem norm_transportChange_sub_le [NeZero n] {a t H M P : ℝ} (ha : 0 < a)
    (haM : a * M ≤ t) (hsmall : 2 * a * M ≤ 1) {o x : Site n} {U : Config N n}
    {A : Form1 N n} {K : Form2 N n} {ψ : Form0 N n} {X : Finset (Site n)}
    (ho : o ∈ X) (hx : x ∈ X) (μ : Fin 4) (hx' : x + unit _ μ ∈ X)
    (hx'' : ∀ ν, x - unit _ ν ∈ X)
    (hb : ∀ b ∈ bondsIn X, IsU (U b.1 b.2) ∧ ‖(U b.1 b.2 : Mat) - 1‖ ≤ t)
    (hA : ∀ ν z, z ∈ X → ‖A ν z‖ ≤ M ∧ ‖A ν z - A ν o‖ ≤ H * t * M)
    (hK : ∀ ν z, z ∈ X → ‖K ν μ z‖ ≤ P ∧ ‖K ν μ z - K ν μ o‖ ≤ H * t * P)
    (hψ : ∀ z ∈ X, ‖ψ z‖ ≤ P ∧ ‖ψ z - ψ o‖ ≤ H * t * P) :
    ‖transportChange a U (expMul a A U) K ψ μ x - currentCentre A K ψ o μ‖ ≤
      (40 + 16 * H) * t * M * P := by
  have hs (ν z) (hz : z ∈ X) : 2 * a * ‖A ν z‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hA ν z hz).1 (by positivity)).trans hsmall
  have hb' (ν) := hb (ν, x - unit n ν) (mem_bondsIn.2 ⟨hx'' ν, by simpa using hx⟩)
  have hd := norm_Ds2_sub_Ds2_expMul_sub_commutator_le (U := U) (A := A) (K := K)
    (x := x) (μ := μ) (A₀ := fun ν ↦ A ν o) (K₀ := fun ν ↦ K ν μ o) ha
    (fun ν _ ↦ (hb' ν).1) (fun ν _ ↦ (hb' ν).2) (fun ν _ ↦ hs ν _ (hx'' ν))
    (fun ν _ ↦ (hA ν _ (hx'' ν)).1) (fun ν _ ↦ (hA ν _ ho).1)
    (fun ν _ ↦ (hK ν _ (hx'' ν)).1) (fun ν _ ↦ (hA ν _ (hx'' ν)).2)
    (fun ν _ ↦ (hK ν _ (hx'' ν)).2)
  obtain ⟨hU, hnear⟩ := hb (μ, x) (mem_bondsIn.2 ⟨hx, hx'⟩)
  have hf := norm_D0_sub_D0_expMul_add_commutator_le (U := U) (A := A) (ψ := ψ)
    (μ := μ) (x := x) ha hU hnear (hs μ _ hx) (hA μ _ hx).1 (hA μ _ ho).1
    (hψ _ hx').1 (hA μ _ hx).2 (hψ _ hx').2
  simp only [transportChange, currentCentre, Pi.add_apply, Pi.sub_apply]
  rw [sub_eq_add_neg (_ • _) (_ • _), add_sub_add_comm, sub_neg_eq_add]
  refine ((norm_add_le _ _).trans (add_le_add hd hf)).trans ?_
  have hM := (norm_nonneg _).trans (hA μ _ hx).1
  have hP := (norm_nonneg _).trans (hψ _ hx).1
  linarith only [mul_le_mul_of_nonneg_right haM (mul_nonneg hM hP)]

variable {h m k : ℕ} [NeZero h] [NeZero m] {β c : ℝ}

local notation "Fine" => nn h m (k + 1) 0
local notation "Coarse" => nn h m (k + 1) 1
local notation "liftSite" => up h m (k + 1) 0
local notation "L" => (2 * h + 1 : ℕ)
local notation "fine" => grid h m (k + 1)
local notation "coarse" => grid h m k
local notation "R" => (9 * h + 4 : ℕ)
local notation "rad" => (5 * L : ℕ)
local notation "af" => Scales.spacing fine 0
local notation "ac" => Scales.spacing coarse 0
local notation "scale(" D ")" => Scales.spacing fine (Data.j D + 1)
local notation "ratio(" D ")" => ac / (scale(D))
local notation "centre(" D "," u "," y ")" =>
  currentCentre (AdF1 u (Data.A D)) (AdF2 u (SecondEntryForms.K (Data.F D)))
    (AdF0 u (SecondEntryForms.ψ (Data.F D))) (liftSite y)

namespace Data

variable (D : ChangeOfBase.Data (h := h) (m := m) (k := k) G β c)

/-- One gauge for both configurations at a site of `S` (Supplement `lem:change-of-base`(iii)).
The move costs only `(a₀ / a_j) ρ` in this gauge. -/
theorem exists_near_pair {y : Site Coarse} (hy : y ∈ D.S) :
    ∃ u : Site Fine → GLN, (∀ x, u x ∈ G.carrier) ∧
      ∀ b ∈ bondsIn (siteBox (liftSite y) rad),
        IsU (D.U.gauge u b.1 b.2) ∧ IsU (D.moved.gauge u b.1 b.2) ∧
        ‖(D.U.gauge u b.1 b.2 : Mat) - 1‖ ≤ ratio(D) * c ∧
        ‖(D.moved.gauge u b.1 b.2 : Mat) - 1‖ ≤ 2 * (ratio(D) * c) ∧
        ‖(D.U.gauge u b.1 b.2 : Mat) - D.moved.gauge u b.1 b.2‖ ≤ ratio(D) * D.ρ := by
  obtain ⟨-, u, B, hu, hB⟩ := D.near y hy
  have hbox := boxR_eq_siteBox (liftSite y) (6 * L)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hbox
  rw [hbox] at hB
  have hi (x) : IsU (u x) := G.unitary _ (hu x)
  have ha := (fine).spacing_pos 0
  have hr := (fine).spacing_pos (D.j + 1)
  have hq := div_pos ((coarse).spacing_pos 0) hr
  refine ⟨u, hu, fun b hb ↦ ?_⟩
  obtain ⟨hz, hz'⟩ := mem_bondsIn.1 (bondsIn_mono
    (siteBox_mono (liftSite y) (show rad ≤ 6 * L by omega)) hb)
  obtain ⟨hm, hs, he⟩ := hB b.1 b.2 hz hz'
  have hnear : ‖(D.U.gauge u b.1 b.2 : Mat) - 1‖ ≤ ratio(D) * c := by
    rw [he, mul_smul]
    refine (norm_expU_I_smul_sub_one_le (G.smul_mem_lie hm af).1).trans ?_
    rw [norm_smul, norm_real, Real.norm_of_nonneg ha.le]
    calc
      _ ≤ ac * ‖B b.1 b.2‖ := mul_le_mul_of_nonneg_right
        (((fine).spacing_monotone (Nat.zero_le 1)).trans_eq (grid_spacing 0).symm) (norm_nonneg _)
      _ = ratio(D) * (scale(D) * ‖B b.1 b.2‖) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hq.le
  have hsub : ‖(D.U.gauge u b.1 b.2 : Mat) - D.moved.gauge u b.1 b.2‖ ≤ ratio(D) * D.ρ := by
    simp only [Config.gauge, Units.val_mul]
    rw [← sub_mul, ← mul_sub, CStarRing.norm_mul_mem_unitary _ (hi _).inv,
      CStarRing.norm_mem_unitary_mul _ (hi _), norm_sub_rev]
    exact (D.norm_moved_sub_le _ _).trans (by simpa only [grid_spacing D.j] using
      D.spacing_mul_norm_A_le)
  refine ⟨((hi _).mul (D.gauge.gauge _ _)).mul (hi _).inv,
    ((hi _).mul (D.isGField_moved.gauge _ _)).mul (hi _).inv, hnear, ?_, hsub⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (D.U.gauge u b.1 b.2 : Mat) _).trans ?_
  rw [norm_sub_rev _ (D.U.gauge u b.1 b.2 : Mat), two_mul]
  exact add_le_add (hsub.trans (mul_le_mul_of_nonneg_left D.ρ_le hq.le)) hnear

/-- The two lattices share the data scale (Supplement `lem:change-of-base`(iii)).
The fine spacing ratio is bounded by the coarse one and hence by its Hölder power. -/
theorem spacing_ratios (hβ : β ≤ 1) :
    af / scale(D) ≤ ratio(D) ∧ ratio(D) ≤ 1 ∧ ratio(D) ≤ (ratio(D)) ^ β := by
  have hr := (fine).spacing_pos (D.j + 1)
  have ha : ac = (fine).spacing 1 := grid_spacing 0
  have hq := div_pos ((coarse).spacing_pos 0) hr
  have hq' : ratio(D) ≤ 1 :=
    (div_le_one hr).2 (ha.trans_le ((fine).spacing_monotone (by omega)))
  exact ⟨div_le_div_of_nonneg_right
    (((fine).spacing_monotone (Nat.zero_le 1)).trans_eq ha.symm) hr.le, hq',
    by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hq hq' hβ⟩

/-- The unitary link estimate used both for oscillation and for the Taylor errors
in Supplement `lem:change-of-base`(iii). -/
private theorem isU_and_norm_gauge_sub_one_le (hc : c ≤ 1) {δ : ℝ} (hδ : ratio(D) ≤ δ)
    {y : Site Coarse} {u : Site Fine → GLN} (hu : ∀ x, u x ∈ G.carrier)
    (hb : ∀ b ∈ bondsIn (siteBox (liftSite y) rad),
      ‖(D.U.gauge u b.1 b.2 : Mat) - 1‖ ≤ ratio(D) * c)
    (b) (hmem : b ∈ bondsIn (siteBox (liftSite y) R)) :
    IsU (D.U.gauge u b.1 b.2) ∧ ‖(D.U.gauge u b.1 b.2 : Mat) - 1‖ ≤ δ := by
  have hq := div_pos ((coarse).spacing_pos 0) ((fine).spacing_pos (D.j + 1))
  have he := hb b (bondsIn_mono (siteBox_mono _ (by omega : R ≤ rad)) hmem)
  exact ⟨G.unitary _ (Config.gauge_mem D.gauge hu _ _),
    he.trans ((mul_le_of_le_one_right hq.le hc).trans hδ)⟩

/-- The box used for the Hölder tests and the plaquettes used for the gradient and size
bounds lie in the six-block neighbourhood of Supplement `lem:change-of-base`(iii). -/
private theorem siteBox_and_plaqCorners_subset_X {y : Site Coarse} (hy : y ∈ D.S) :
    siteBox (liftSite y) (R + 3) ⊆ D.X ∧
      ∀ z ∈ siteBox (liftSite y) R, ∀ κ ν, plaqCorners z κ ν ⊆ D.X := by
  have hX : siteBox (liftSite y) (R + 3) ⊆ D.X := by
    have hbox := boxR_eq_siteBox (liftSite y) (6 * L)
    rw [Nat.cast_mul, Nat.cast_ofNat] at hbox
    have hsub := (D.near y hy).1
    rw [hbox] at hsub
    exact (siteBox_mono _ (by have := NeZero.pos h; omega : R + 3 ≤ 6 * L)).trans hsub
  refine ⟨hX, fun z hz κ ν ↦ plaqCorners_subset_of_plaqCell fun p hp ↦ hX ?_⟩
  have hh := ofs_mem_siteBox_of_mem_boxHull (fun _ h ↦ mem_Icc_of_mem_plaqCell h)
    (x := z) (x' := z) (subset_boxHull _ (Or.inl hp))
  rw [mem_siteBox, dinf_self] at hh
  exact mem_siteBox.2 ((dinf_triangle _ z _).trans (by have := mem_siteBox.1 hz; omega))

/-- Linear oscillation bound for the move in the local gauge of Supplement
`lem:change-of-base`(iii). The link bound on the box of radius `5L` is assumed here and
holds for the gauge in `exists_near_pair`. The covariant gradient gives the factor
`a₀ / a_j` before passing to the Hölder bound for the three fields. -/
theorem norm_adF1_sub_centre_le (hβ : β ≤ 1) (hc : c ≤ 1)
    {y : Site Coarse} (hy : y ∈ D.S) {u : Site Fine → GLN} (hu : ∀ x, u x ∈ G.carrier)
    (hb : ∀ b ∈ bondsIn (siteBox (liftSite y) rad),
      ‖(D.U.gauge u b.1 b.2 : Mat) - 1‖ ≤ ratio(D) * c)
    (ν : Fin 4) (x : Site Fine) (hx : x ∈ siteBox (liftSite y) R) :
    ‖AdF1 u D.A ν x‖ ≤ D.ρ / scale(D) ∧
      ‖AdF1 u D.A ν x - AdF1 u D.A ν (liftSite y)‖ ≤
        12 * (R : ℝ) * ratio(D) * (D.ρ / scale(D)) := by
  have hr := (fine).spacing_pos (D.j + 1)
  have ha := (fine).spacing_pos 0
  have hM := div_nonneg D.ρ_nonneg hr.le
  have hq := div_pos ((coarse).spacing_pos 0) hr
  have hi (z) : IsU (u z) := G.unitary _ (hu z)
  have hnear := D.isU_and_norm_gauge_sub_one_le hc le_rfl hu hb
  have hA (z) : ‖D.A ν z‖ ≤ D.ρ / scale(D) :=
    (Form1.norm_apply_le _ _ _).trans ((le_div_iff₀' hr).2 D.move)
  refine ⟨by rw [AdF1, G.opNorm_Ad (hu x)]; exact hA x,
    norm_Ad_sub_of_bonds hi hq.le hM hnear (f := D.A ν) (fun z _ ↦ hA z) ?_ hx⟩
  intro b hb'
  have hp := (D.siteBox_and_plaqCorners_subset_X hy).2 _ (mem_bondsIn.1 hb').1 b.1 ν
  refine (norm_Ad_sub_eq (S := fine) (U := D.U) (c := D.A) (x := b.2) b.1 ν).trans_le ?_
  calc
    _ ≤ af * (D.ρ / (scale(D)) ^ 2) := mul_le_mul_of_nonneg_left
      ((le_div_iff₀' (by positivity)).2 (D.grad _ _ _ (plaqIn_coe_iff.2 hp))) ha.le
    _ = af / scale(D) * (D.ρ / scale(D)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (D.spacing_ratios hβ).1 hM

local notation "t[" h ", " m ", " k ", " D "]" =>
  Scales.spacing (grid h m (k + 1)) (Data.j D + 1)
local notation "q[" h ", " m ", " k ", " D "]" => Scales.spacing (grid h m k) 0 / t[h, m, k, D]

/-- Size and oscillation of the three gauged fields in the calculation of the two transport
terms of `p_Δ` (Supplement `lem:change-of-base`(iii), `eq:change-of-base-commutator`).
On the box of radius `R = 9h + 4` about the lifted site, the differences from the centre
are bounded by `12 R (a₀ / a_j)^β` times the respective size bounds. The link bound on the
box of radius `5L` is assumed here and follows for the gauge in `exists_near_pair`. -/
theorem norm_adFields_sub_centre_le [NeZero N] (G : GaugeGroup N) (h : ℕ) [NeZero h]
    {β c : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hc : c ≤ 1)
    {m k : ℕ} [NeZero m] (D : ChangeOfBase.Data (h := h) (m := m) (k := k) G β c)
    (y : Site (nn h m (k + 1) 1)) (hy : y ∈ D.S)
    (u : Site (nn h m (k + 1) 0) → GLN) (hu : ∀ x, u x ∈ G.carrier)
    (hb : ∀ b ∈ bondsIn (siteBox (up h m (k + 1) 0 y) (5 * (2 * h + 1))),
      ‖(D.U.gauge u b.1 b.2 : Mat) - 1‖ ≤ q[h, m, k, D] * c) :
    (∀ ν x, x ∈ siteBox (up h m (k + 1) 0 y) (9 * h + 4) →
      ‖AdF1 u D.A ν x‖ ≤ D.ρ / t[h, m, k, D] ∧
      ‖AdF1 u D.A ν x - AdF1 u D.A ν (up h m (k + 1) 0 y)‖ ≤
        12 * ((9 * h + 4 : ℕ) : ℝ) * q[h, m, k, D] ^ β * (D.ρ / t[h, m, k, D])) ∧
    (∀ ν μ x, x ∈ siteBox (up h m (k + 1) 0 y) (9 * h + 4) →
      ‖AdF2 u D.F.K ν μ x‖ ≤ D.γ / t[h, m, k, D] ^ 2 ∧
      ‖AdF2 u D.F.K ν μ x - AdF2 u D.F.K ν μ (up h m (k + 1) 0 y)‖ ≤
        12 * ((9 * h + 4 : ℕ) : ℝ) * q[h, m, k, D] ^ β * (D.γ / t[h, m, k, D] ^ 2)) ∧
    (∀ x ∈ siteBox (up h m (k + 1) 0 y) (9 * h + 4),
      ‖AdF0 u D.F.ψ x‖ ≤ D.γ / t[h, m, k, D] ^ 2 ∧
      ‖AdF0 u D.F.ψ x - AdF0 u D.F.ψ (up h m (k + 1) 0 y)‖ ≤
        12 * ((9 * h + 4 : ℕ) : ℝ) * q[h, m, k, D] ^ β * (D.γ / t[h, m, k, D] ^ 2)) := by
  let o := up h m (k + 1) 0 y
  let s := grid h m (k + 1)
  let r := 9 * h + 4
  let t := t[h, m, k, D]
  let q := q[h, m, k, D]
  have ht : 0 < t := s.spacing_pos _
  have ha := s.spacing_pos 0
  have hM := div_nonneg D.ρ_nonneg ht.le
  have hP := div_nonneg D.γ_nonneg (sq_nonneg t)
  have hq : 0 < q := div_pos ((grid h m k).spacing_pos 0) ht
  obtain ⟨hf, -, hqβ⟩ := D.spacing_ratios hβ.2.le
  have hnear := D.isU_and_norm_gauge_sub_one_le hc hqβ hu hb
  obtain ⟨hX, hp⟩ := D.siteBox_and_plaqCorners_subset_X hy
  have hi (z) : IsU (u z) := G.unitary _ (hu z)
  have hsub := (siteBox_mono o (by omega : r ≤ r + 3)).trans hX
  have hK (ν μ z) (h : z ∈ siteBox o r) : ‖D.F.K ν μ z‖ ≤ D.γ / t ^ 2 :=
    (le_div_iff₀' (by positivity)).2 (D.size.K_le z (hsub h) ν μ (hp z h ν μ))
  have hψ (z) (h : z ∈ siteBox o r) : ‖D.F.ψ z‖ ≤ D.γ / t ^ 2 :=
    (le_div_iff₀' (by positivity)).2 (D.size.ψ_le z (hsub h) (hsub h))
  -- Compare the one-bond Hölder factor with the coarse spacing ratio.
  have hn : 2 < nn h m (k + 1) 0 := lt_of_lt_of_le (by omega : 2 < 4 * h + 4)
    (four_mul_add_four_le_nn (NeZero.pos h) (NeZero.pos m) (Nat.succ_pos k))
  have hs := Nat.one_le_pow (D.j + 1) s.L s.L_pos
  have hpow : D.γ / t ^ 2 * (1 / (↑(s.L ^ (D.j + 1)) : ℝ)) ^ β ≤
      q ^ β * (D.γ / t ^ 2) := by
    rw [Nat.cast_pow, one_div, ← Scales.spacing_zero_div_spacing, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hf hβ.1.le) hP
  refine ⟨?_, ?_, ?_⟩
  · intro ν z hz
    obtain ⟨hA, hd⟩ := D.norm_adF1_sub_centre_le hβ.2.le hc hy hu hb ν z hz
    exact ⟨hA, hd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hqβ (by positivity)) hM)⟩
  · intro ν μ z hz
    refine ⟨by rw [AdF2, G.opNorm_Ad (hu z)]; exact hK ν μ z hz,
      norm_Ad_sub_of_bonds hi (hq.le.trans hqβ) hP hnear (hK ν μ) (fun b hb' ↦ ?_) hz⟩
    exact (norm_Ad_sub_le_of_holder D.size.K_holder hn hs hX (ν, μ)
      (fun _ hp ↦ mem_Icc_of_mem_plaqCell hp) b hb').trans hpow
  · intro z hz
    refine ⟨by rw [AdF0, G.opNorm_Ad (hu z)]; exact hψ z hz,
      norm_Ad_sub_of_bonds hi (hq.le.trans hqβ) hP hnear hψ (fun b hb' ↦ ?_) hz⟩
    exact (norm_Ad_sub_le_of_holder D.size.ψ_holder hn hs hX ()
      (fun _ hp ↦ mem_Icc_of_mem_siteCell hp) b hb').trans hpow

/-- The fine change at all bonds read by the lift, compared with the commutator at the
lifted first end in the same gauge (Supplement `lem:change-of-base`(iii)). -/
theorem norm_fineChange_sub_le (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hc : c ≤ 1 / 2)
    {y : Site Coarse} (hy : y ∈ D.S) {u : Site Fine → GLN} (hu : ∀ x, u x ∈ G.carrier)
    (hb : ∀ b ∈ bondsIn (siteBox (liftSite y) rad),
      IsU (D.U.gauge u b.1 b.2) ∧ ‖(D.U.gauge u b.1 b.2 : Mat) - 1‖ ≤ ratio(D) * c)
    (μ : Fin 4) (x : Site Fine) (hx : dinf x (liftSite y) ≤ 9 * h + 3) :
    ‖AdF1 u (transportChange af D.U D.moved D.F.K D.F.ψ) μ x - centre(D, u, y) μ‖ ≤
      (40 + 16 * (12 * (R : ℝ))) * (ratio(D)) ^ β * (D.ρ / scale(D)) *
        (D.γ / (scale(D)) ^ 2) := by
  let o := liftSite y
  change dinf x o ≤ 9 * h + 3 at hx
  have hr := (fine).spacing_pos (D.j + 1)
  have hρ := D.ρ_nonneg
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hγ := D.γ_nonneg
    have ha := (coarse).spacing_pos 0
    rw [Subsingleton.elim (_ - _ : Matrix (Fin 0) (Fin 0) ℂ) 0, norm_zero]
    positivity
  have : NeZero N := ⟨hN.ne'⟩
  have hc₁ : c ≤ 1 := hc.trans (by norm_num)
  have hlink (b) (e : b ∈ bondsIn (siteBox o rad)) := (hb b e).2
  obtain ⟨hf, hq₁, ht⟩ := D.spacing_ratios hβ.2.le
  have hnear := D.isU_and_norm_gauge_sub_one_le hc₁ ht hu hlink
  obtain ⟨hA, hK, hψ⟩ := norm_adFields_sub_centre_le G h hβ hc₁ D y hy u hu hlink
  have ha := (fine).spacing_pos 0
  have hsmall : af * (D.ρ / scale(D)) ≤ D.ρ := by
    rw [mul_div_left_comm]
    exact mul_le_of_le_one_right hρ (hf.trans hq₁)
  rw [← transportChange_gauge, moved, ← DirectAction.expMul_gauge']
  refine norm_transportChange_sub_le ha ?_ (by linarith only [hsmall, D.ρ_le, hc])
    (self_mem_siteBox o R) (mem_siteBox.2 (by omega)) μ (mem_siteBox.2 ((dinf_triangle _ x _).trans
      (by have := dinf_add_unit x μ; omega))) (fun ν ↦ mem_siteBox.2 ((dinf_triangle _ x _).trans
      (by have := dinf_sub_unit x ν; omega))) hnear hA (fun ν ↦ hK ν μ) hψ
  rw [mul_div_left_comm, mul_comm]
  exact (mul_le_of_le_one_right (by positivity) (D.ρ_le.trans hc₁)).trans (hf.trans ht)

end Data

/-- Coarse comparison still required in Supplement `lem:change-of-base`(iii). The coarse
change on the based forms must approximate the signed commutator of the fine data at
the lifted first end, using the same gauge as in the fine estimate. -/
theorem exists_norm_coarseChange_sub_le [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (h : ℕ) [NeZero h] {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ ∀ {c : ℝ}, 0 < c → c ≤ d →
      ∀ {m k : ℕ} [NeZero m] (D : Data (h := h) (m := m) (k := k) G β c), ∀ y ∈ D.S,
      ∀ u : Site (nn h m (k + 1) 0) → GLN, (∀ x, u x ∈ G.carrier) →
      (∀ b ∈ bondsIn (siteBox (up h m (k + 1) 0 y) (5 * (2 * h + 1))),
        ‖(D.U.gauge u b.1 b.2 : Mat) - 1‖ ≤
          (grid h m k).spacing 0 / (grid h m (k + 1)).spacing (D.j + 1) * c) →
      ∀ μ, ‖Ad (u (up h m (k + 1) 0 y))
          (transportChange ((grid h m k).spacing 0) D.avgU D.V D.based.K D.based.ψ μ y) -
        currentCentre (AdF1 u D.A) (AdF2 u D.F.K) (AdF0 u D.F.ψ) (up h m (k + 1) 0 y) μ‖ ≤
        C * ((grid h m k).spacing 0 / (grid h m (k + 1)).spacing (D.j + 1)) ^ β *
          (D.ρ / (grid h m (k + 1)).spacing (D.j + 1)) *
          (D.γ / (grid h m (k + 1)).spacing (D.j + 1) ^ 2) := by
  sorry

/-- Subtraction in the common gauge, including the cost of undoing the site factor
(Supplement `lem:change-of-base`(iii)). The conjugation errors only read the reference
lift and the frozen centre. -/
theorem norm_pullback_sub_le {u v : GLN} (hu : IsU u) (hv : IsU v) (P P' T W Z : Mat) :
    ‖(Ad v⁻¹ P' - P) + (Ad v⁻¹ T - W)‖ ≤
      ‖Ad u P - Ad u P'‖ + ‖Ad u T - Z‖ + ‖Ad u W - Z‖ +
        2 * ‖(v : Mat) - 1‖ * (‖Ad u P‖ + ‖Z‖) := by
  have key (X Y : Mat) : ‖Ad v⁻¹ X - Y‖ ≤ ‖Ad u X - Ad u Y‖ +
      2 * ‖(v : Mat) - 1‖ * ‖Ad u Y‖ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Ad v⁻¹ Y) _).trans ?_
    rw [← Ad_sub, ← Ad_sub, SupportCont.opNorm_Ad_unitary hv.inv,
      SupportCont.opNorm_Ad_unitary hu, SupportCont.opNorm_Ad_unitary hu,
      ← norm_inv_sub_one' hv]
    exact add_le_add le_rfl (norm_Ad_sub_le_of_isU hv.inv _)
  have he := key T (Ad u⁻¹ Z)
  rw [← Ad_mul, mul_inv_cancel, Ad_one] at he
  have hw : ‖Ad u⁻¹ Z - W‖ = ‖Ad u W - Z‖ := by
    rw [norm_sub_rev, ← SupportCont.opNorm_Ad_unitary hu (W - _), Ad_sub, ← Ad_mul,
      mul_inv_cancel, Ad_one]
  refine (norm_add_le _ _).trans ((add_le_add (key P' P)
    ((norm_sub_le_norm_sub_add_norm_sub _ (Ad u⁻¹ Z) _).trans
      (add_le_add he hw.le))).trans_eq ?_)
  rw [norm_sub_rev (Ad u P')]
  ring

namespace Data

variable (D : ChangeOfBase.Data (h := h) (m := m) (k := k) G β c)

/-- The size of the centre in the selected gauge (Supplement `lem:change-of-base`(iii)). -/
theorem norm_centre_le {y : Site Coarse} (hy : y ∈ D.S) {u : Site Fine → GLN}
    (hu : ∀ x, u x ∈ G.carrier) (μ : Fin 4) :
    ‖centre(D, u, y) μ‖ ≤ 8 * (D.ρ / scale(D)) * (D.γ / (scale(D)) ^ 2) := by
  have hr := (fine).spacing_pos (D.j + 1)
  have hb := mem_innerBondsIn_X (D.mem_nbhd hy) (x := liftSite y) (by simp) μ
  have ho := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn _ hb)).1
  refine norm_currentCentre_le (fun ν ↦ ?_) μ (fun ν hν ↦ ?_) ?_
  · rw [AdF1, G.opNorm_Ad (hu _)]
    exact (Form1.norm_apply_le _ _ _).trans ((le_div_iff₀' hr).2 D.move)
  · rw [AdF2, G.opNorm_Ad (hu _)]
    exact (le_div_iff₀' (by positivity)).2
      (D.size.K_le _ ho ν μ (mem_innerBondsIn.1 hb ν hν).1)
  · rw [AdF0, G.opNorm_Ad (hu _)]
    exact (le_div_iff₀' (by positivity)).2 (D.size.ψ_le _ ho ho)

/-- Regroup the three terms of Supplement `lem:change-of-base`(iii) at a bond of `S`. -/
theorem defect_p_eq_add_transportChange {y : Site Coarse} (hy : y ∈ D.S) (μ : Fin 4) :
    D.defect.p μ y = (Ad (D.v y)⁻¹ (straightLiftT D.moved (Nat.succ_pos k) ⊤ D.F.p μ y) -
      straightLiftT D.U (Nat.succ_pos k) ⊤ D.F.p μ y) +
      (Ad (D.v y)⁻¹ (straightLiftT D.moved (Nat.succ_pos k) ⊤
        (transportChange af D.U D.moved D.F.K D.F.ψ) μ y) -
        transportChange ac D.avgU D.V D.based.K D.based.ψ μ y) := by
  rw [D.defect_p_eq_three_terms y hy]
  simp only [transportChange, map_add, Pi.add_apply, Ad_add]
  abel

end Data

/-- Accounting for the two spacings in Supplement `lem:change-of-base`(iii).
Here `B` bounds the error after subtraction, `a` the gauged links' distance to one,
and `v` the deviation of the site factor. -/
private theorem scaled_defect_le {q t ρ γ a v K J F C V B r : ℝ}
    (hr : 0 < r) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hγ : 0 ≤ γ) (hq : 0 ≤ q) (hqt : q ≤ t)
    (hat : a ≤ t) (hv' : v ≤ V * (q * ρ))
    (hK : 0 ≤ K) (hJ : 0 ≤ J) (hV : 0 ≤ V)
    (hB : B ≤ K * (q * ρ) * (γ / r ^ 3) +
      J * (F * t * (ρ / r) * (γ / r ^ 2) + a * (8 * (ρ / r) * (γ / r ^ 2))) +
      C * t * (ρ / r) * (γ / r ^ 2) +
      2 * v * (K * (γ / r ^ 3) + 8 * (ρ / r) * (γ / r ^ 2))) :
    r ^ 3 * B ≤ (K + J * (F + 8) + C + 2 * V * (K + 8)) * t * ρ * γ := by
  have ht := hq.trans hqt
  have hv'' : v ≤ V * (t * ρ) := hv'.trans (by gcongr)
  refine (mul_le_mul_of_nonneg_left hB (by positivity)).trans ?_
  calc
    _ ≤ r ^ 3 * (K * (t * ρ) * (γ / r ^ 3) +
        J * (F * t * (ρ / r) * (γ / r ^ 2) + t * (8 * (ρ / r) * (γ / r ^ 2))) +
        C * t * (ρ / r) * (γ / r ^ 2) +
        2 * (V * (t * ρ)) * (K * (γ / r ^ 3) + 8 * (1 / r) * (γ / r ^ 2))) := by
          gcongr
    _ = _ := by field_simp

/-- **The estimate of `p_Δ`** (Supplement `lem:change-of-base`(iii), "the form `p_Δ`"): at the
bonds based in `S`, `a_j³‖p_Δ‖ ≤ C (a₀ / a_j)^β ϱ γ`. In the local gauge at the site the lifted
commutator terms of the fine lattice and those of the coarse lattice are both close to
`i Σ_ν [A'_ν, K_{νμ}] - i [A'_μ, ψ]` at the site (`eq:change-of-base-commutator`). -/
theorem exists_norm_defect_p_le [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats) (h : ℕ)
    [NeZero h] {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ ∀ {c : ℝ}, 0 < c → c ≤ d →
      ∀ {m k : ℕ} [NeZero m] (D : Data (h := h) (m := m) (k := k) G β c), ∀ y ∈ D.S, ∀ μ,
        (grid h m k).spacing D.j ^ 3 * ‖D.defect.p μ y‖ ≤
          C * ((grid h m k).spacing 0 / (grid h m k).spacing D.j) ^ β * D.ρ * D.γ := by
  obtain ⟨d₁, K, hd₁, hK, HP⟩ := exists_norm_straightLiftT_sub_le_on_box N h
  obtain ⟨d₂, J, hd₂, hJ, HT⟩ := exists_norm_straightLiftT_sub_const_le_on_box N h
  obtain ⟨d₃, V, hd₃, hV, Hv⟩ := exists_average_nbhd G hG h
  obtain ⟨d₄, C, hd₄, hC, HW⟩ := exists_norm_coarseChange_sub_le G hG h hβ
  obtain ⟨d, hd, H⟩ := exists_liftRadius N h
  let F : ℝ := 40 + 16 * (12 * ((9 * h + 4 : ℕ) : ℝ))
  refine ⟨min (min (d₁ / 2) (d₂ / 2)) (min (min d₃ d₄) (min (d / 8) (1 / 2))),
    K + J * (F + 8) + C + 2 * V * (K + 8), by positivity, by unfold F; positivity, ?_⟩
  intro c hc hcd m k _ D y hy μ
  obtain ⟨⟨hc₁, hc₂⟩, ⟨hc₃, hc₄⟩, hc₅, hc'⟩ :
      (c ≤ d₁ / 2 ∧ c ≤ d₂ / 2) ∧ (c ≤ d₃ ∧ c ≤ d₄) ∧ c ≤ d / 8 ∧ c ≤ 1 / 2 := by
    simpa only [le_min_iff] using hcd
  let r := (grid h m (k + 1)).spacing (D.j + 1)
  let q := (grid h m k).spacing 0 / r
  let a := 2 * (q * c)
  have hr : 0 < r := (grid h m (k + 1)).spacing_pos _
  have hq : 0 < q := div_pos ((grid h m k).spacing_pos 0) hr
  have hρ := D.ρ_nonneg
  have hγ := D.γ_nonneg
  obtain ⟨-, hq₁, ht⟩ := D.spacing_ratios hβ.2.le
  have ha : 0 ≤ a := by unfold a; positivity
  have hac : a ≤ 2 * c :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hc.le hq₁) zero_le_two
  have hat : a ≤ q := by unfold a; linarith only [mul_le_mul_of_nonneg_left hc' hq.le]
  have hs : 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * (4 * a) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith only [hac, hc₅] : 4 * a ≤ d)
      (by positivity)).trans H
  obtain ⟨u, hu, hb⟩ := D.exists_near_pair hy
  have hi (x) : IsU (u x) := G.unitary _ (hu x)
  have hn := four_mul_add_four_le_nn (m := m) (NeZero.pos h) (NeZero.pos m) (Nat.succ_pos k)
  have hqa : q * c ≤ a := by unfold a; exact le_mul_of_one_le_left (mul_pos hq hc).le one_le_two
  have hU (b) (e : b ∈ bondsIn (siteBox (up h m (k + 1) 0 y) (5 * (2 * h + 1)))) :=
    And.intro (hb b e).1 ((hb b e).2.2.1.trans hqa)
  have hW (b) (e : b ∈ bondsIn (siteBox (up h m (k + 1) 0 y) (5 * (2 * h + 1)))) :=
    And.intro (hb b e).2.1 (hb b e).2.2.2.1
  -- The change of lift on p and the lifted change of transport.
  have hp₀ (κ x) (hx : dinf x (up h m (k + 1) 0 y) ≤ 9 * h + 3) :
      ‖AdF1 u D.F.p κ x‖ ≤ D.γ / r ^ 3 := by
    have hmem := Data.mem_innerBondsIn_X (D.mem_nbhd hy) hx κ
    rw [AdF1, G.opNorm_Ad (hu _), le_div_iff₀' (by positivity)]
    exact D.size.p_le (κ, x) hmem (mem_bondsIn.1 (innerBondsIn_subset_bondsIn _ hmem)).1
  have hp := HP (m := m) (k := k + 1) (j := 0) (Nat.succ_pos k) hn
    (W := D.U.gauge u) (W' := D.moved.gauge u)
    y ha (by linarith only [hac, hc₁]) (mul_nonneg hq.le hρ)
    (fun b e ↦ ⟨(hU b e).1, (hW b e).1, (hU b e).2, (hW b e).2, (hb b e).2.2.2.2⟩)
    (g := AdF1 u D.F.p) (M := D.γ / r ^ 3) (by positivity) hp₀ μ
  have hT := HT (m := m) (k := k + 1) (j := 0) (Nat.succ_pos k) hn (W := D.moved.gauge u)
    y ha (by linarith only [hac, hc₂]) hW
    (η := F * q ^ β * (D.ρ / r) * (D.γ / r ^ 2)) (by unfold F; positivity)
    (Z := currentCentre (AdF1 u D.A) (AdF2 u D.F.K) (AdF0 u D.F.ψ) (up h m (k + 1) 0 y))
    (M := 8 * (D.ρ / r) * (D.γ / r ^ 2))
    (g := AdF1 u (transportChange ((grid h m (k + 1)).spacing 0) D.U D.moved D.F.K D.F.ψ))
    (D.norm_centre_le hy hu)
    (D.norm_fineChange_sub_le hβ hc' hy hu (fun b e ↦ ⟨(hb b e).1, (hb b e).2.2.1⟩)) μ
  rw [straightLiftT_gauge_of_near (k := k + 1) (W := D.U) (Nat.succ_pos k) hn hi y ha hs hU,
    straightLiftT_gauge_of_near (k := k + 1) (W := D.moved)
      (Nat.succ_pos k) hn hi y ha hs hW] at hp
  rw [straightLiftT_gauge_of_near (k := k + 1) (W := D.moved)
    (Nat.succ_pos k) hn hi y ha hs hW] at hT
  have hw := HW hc hc₄ D y hy u hu (fun b e ↦ (hb b e).2.2.1) μ
  obtain ⟨hv, hv', -⟩ := Hv hc hc₃ D y (D.mem_nbhd hy)
  rw [mul_assoc] at hv'
  have he := D.spacing_mul_norm_A_le
  rw [grid_spacing D.j] at he
  rw [D.defect_p_eq_add_transportChange hy, grid_spacing D.j]
  refine scaled_defect_le (F := F) hr hρ (D.ρ_le.trans (by linarith only [hc'])) hγ hq.le ht
    (hat.trans ht) (hv'.trans (mul_le_mul_of_nonneg_left he hV)) hK hJ hV ?_
  refine (norm_pullback_sub_le (hi (up h m (k + 1) 0 y)) (G.unitary _ hv) _ _ _ _
    (currentCentre (AdF1 u D.A) (AdF2 u D.F.K) (AdF0 u D.F.ψ) (up h m (k + 1) 0 y) μ)).trans ?_
  refine add_le_add (add_le_add (add_le_add ?_ ?_) hw) ?_
  · exact hp.2
  · exact hT
  exact mul_le_mul_of_nonneg_left (add_le_add hp.1 (D.norm_centre_le hy hu μ)) (by positivity)

end CoreLean.WilsonLoop.ChangeOfBase
