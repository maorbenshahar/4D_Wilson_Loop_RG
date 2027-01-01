module

public import CoreLean.WilsonLoop.Core.GradientProductGauge
public import CoreLean.WilsonLoop.Core.TensorDivergenceNear
public import CoreLean.WilsonLoop.Core.TwoRunNeighbouringFields
import CoreLean.DA4
import CoreLean.DD1a
import CoreLean.LAGridExtend
import CoreLean.VW3e1
import CoreLean.WilsonLoop.Core.GradientCoefficientDifference
import CoreLean.WilsonLoop.Core.HessCoefficientDifference
import CoreLean.WilsonLoop.Core.MovedAverageCurvature
import CoreLean.WilsonLoop.Core.PairSpaceGauge
import CoreLean.WilsonLoop.Core.SourceMapBounds
import CoreLean.WilsonLoop.Core.SourceMapLocality
import CoreLean.WilsonLoop.Core.TransportCorrectionDifference
import CoreLean.WilsonLoop.Core.TwoLatticeLiftTranspose
import CoreLean.WilsonLoop.Core.TwoRunCubeLipschitz
import CoreLean.WilsonLoop.Core.TwoRunFirstRemainderLocal
import CoreLean.WilsonLoop.Core.TwoRunGradientDataB
import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects
import CoreLean.WilsonLoop.Core.TwoRunResponseSamples

/-!
# The local products in the gradients of two runs

In Supplement `prop:two-run-gradients`, the coefficients have size `r` while the curvatures
have size `α + r`. We keep them separate when applying `lem:two-lattice-products`.

`TwoRunStep.exists_isTensorFormNear_productDefect` gives `eq:tensor-form` in one gauge
for both the first product defect and the difference of the two product defects.
-/

public section
noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkBridge WalkLocal
  WalkFamilies PairConcrete LatticePaths BlockHolonomies RelativeAverage RegularAverages Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace ParameterFamilies

variable {T : SeqDom} {m n : ℕ} {κ : ℝ}

/-- The local part `q - h` of the value entry in Supplement `prop:two-run-gradients`. -/
def gradientProducts (E : ParameterFamilies T hG m n κ) (Yc : Set (Tor (ellT T.L T.mT)))
    (σ : Finset (Tor (ellT T.L T.mT))) (s : Tor (ellT T.L T.mT) → ℂ) (Φ : Quad T N)
    (A' : Form1 N (SequenceAverages.N0 T)) : Form1 N (SequenceAverages.N0 T) :=
  bondProduct (gradientCoeff (aC T) Φ.U (E.unshift Yc σ s Φ A'))
      (curv (aC T) hG (E.movedConfig Yc σ s Φ A')) -
    bondProduct (hessCommCoeff Φ.U A') (curv (aC T) hG Φ.U)

end ParameterFamilies

namespace TwoRunStep

/-- `𝓛ᵀq^B - q^A`, the first products alone in Supplement `eq:gradient-products`. -/
def firstProductDefect (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
    (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ)
    (A' : Form1 N (SequenceAverages.N0 T.shift.fine)) : Form1 N (SequenceAverages.N0 T.A) :=
  firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
      (bondProduct (gradientCoeff (aC T.shift.fine) T.quadB.U (T.famB.unshift Yc σ s T.quadB A'))
        (curv (aC T.shift.fine) hG (T.famB.movedConfig Yc σ s T.quadB A'))) -
    bondProduct (gradientCoeff (aC T.A) T.quadA.U
        (T.famA.unshift Yc σ s T.quadA (T.shiftedArgument Yc σ s A')))
      (curv (aC T.A) hG (T.famA.movedConfig Yc σ s T.quadA (T.shiftedArgument Yc σ s A')))

/-- The difference of the local products, `g` in Supplement `prop:two-run-gradients`. -/
def productDefect (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
    (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ)
    (A' : Form1 N (SequenceAverages.N0 T.shift.fine)) : Form1 N (SequenceAverages.N0 T.A) :=
  firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
      (T.famB.gradientProducts Yc σ s T.quadB A') -
    T.famA.gradientProducts Yc σ s T.quadA (T.shiftedArgument Yc σ s A')

section LocalProducts

omit [NeZero N]
open BlockPaths LatticeKappa
variable {n m : ℕ}

/-- The two coefficient families in Supplement `prop:two-run-gradients`. -/
private def coeff (first : Bool) (a : ℝ) (U : Config N n) (A : Form1 N n) :=
  if first then gradientCoeff a U A else hessCommCoeff U A

private theorem product_gauge (first : Bool) (a : ℝ) (U : Config N n) (A : Form1 N n)
    (R : Form2 N n) (u : Site n → GLN) :
    bondProduct (coeff first a (U.gauge u) (AdF1 u A)) (AdF2 u R) =
      AdF1 u (bondProduct (coeff first a U A) R) := by
  cases first
  · exact bondProduct_hessCommCoeff_gauge U A R u
  · exact bondProduct_gradientCoeff_gauge a U A R u

/-- The coefficients preserve the real Lie algebra in Supplement `eq:gradient-products`
and the commutator part of `prop:two-run-gradients`. -/
private theorem coeff_bound [NeZero n] (hG : G.LieInput) (first : Bool) {a M : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) {U : Config N n} {A : Form1 N n} (i : GradientIndex)
    (x : Site n) (H : ∀ κ y, dinf y x ≤ 2 →
      U κ y ∈ G.carrier ∧ A κ y ∈ G.lie ∧ ‖A κ y‖ ≤ M) {Z : Mat} (hZ : Z ∈ G.lie) :
    coeff first a U A i.1 i.2.1 x i.2.2 Z ∈ G.lie ∧
      ‖coeff first a U A i.1 i.2.1 x i.2.2 Z‖ ≤ 6 * M * ‖Z‖ := by
  have h := H i.1 x (by simp)
  have hv := H i.2.1 (x - unit n i.2.1) ((dinf_sub_unit ..).trans (by decide))
  cases first
  · let y := if i.2.2 then x - unit n i.2.1 else x
    have hy : dinf y x ≤ 1 := by unfold y; split <;> simp [dinf_sub_unit]
    have hu := H i.1 y (hy.trans (by decide))
    have h₁ := H i.2.1 y (hy.trans (by decide))
    have h₂ := H i.2.1 (y + unit n i.1) (dinf_add_succ hy)
    have h₃ := H i.1 (if i.2.2 then x - unit n i.2.1 else x + unit n i.2.1) (by
      split <;> first | exact (dinf_sub_unit ..).trans (by decide)
                      | exact (dinf_add_unit ..).trans (by decide))
    exact ⟨hessCommCoeff_mem_lie hG _ _ _ _ hu.1 h₁.1 h₁.2.1 h₂.2.1 h₃.2.1 hZ,
      ContinuousLinearMap.le_of_opNorm_le _ ((norm_hessCommCoeff_le _ _ _ _
        (G.unitary _ hu.1) (G.unitary _ h₁.1) h₁.2.2 h₂.2.2 h₃.2.2).trans (by linarith)) Z⟩
  · exact ⟨gradientCoeff_mem_lie hG a _ _ _ _ hv.1 h.2.1 hv.2.1 hZ,
      ContinuousLinearMap.le_of_opNorm_le _ (norm_gradientCoeff_le ha _ _ _ _
        (G.unitary _ hv.1) h.2.1.1 hv.2.1.1 h.2.2 hv.2.2) Z⟩

/-- Coefficient comparison in Supplement `lem:two-lattice-products` for the two offsets. -/
private theorem coeff_sub_bound [NeZero n] [NeZero m] (first : Bool)
    {a b M η : ℝ} (ha : 0 < a) (hb : 0 < b) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (haM : a * M ≤ η) (hbM : b * M ≤ η)
    {U : Config N n} {A : Form1 N n} {V : Config N m} {B : Form1 N m}
    (i : GradientIndex) (x : Site n) (z : Site m)
    (H : ∀ κ y, dinf y x ≤ 2 → IsU (U κ y) ∧ ‖AdL (U κ y) - 1‖ ≤ 2 * η ∧
      IsSelfAdjoint (A κ y) ∧ ‖A κ y‖ ≤ M)
    (J : ∀ κ w, dinf w z ≤ 2 → IsU (V κ w) ∧ ‖AdL (V κ w) - 1‖ ≤ 2 * η ∧
      IsSelfAdjoint (B κ w) ∧ ‖B κ w‖ ≤ M)
    (D : ∀ κ y w, dinf y x ≤ 2 → dinf w z ≤ 2 → ‖B κ w - A κ y‖ ≤ M * η) (Z : Mat) :
    ‖coeff first b V B i.1 i.2.1 (ofs z (-i.shift.d)) i.2.2 Z -
      coeff first a U A i.1 i.2.1 x i.2.2 Z‖ ≤ 10 * η * (6 * M) * ‖Z‖ := by
  have hMη := mul_nonneg hM hη
  have hy : dinf (ofs x i.shift.d) x ≤ 1 :=
    GridMaps.dinf_ofs_self_le x (by simpa using i.shift.bound)
  have hw : dinf (ofs z (-i.shift.d)) z ≤ 1 :=
    GridMaps.dinf_ofs_self_le z (by simpa using i.shift.bound)
  cases first
  · let y := ofs x i.shift.d
    have hy' : dinf y x ≤ 2 := hy.trans (by decide)
    have hz : dinf z z ≤ 2 := by simp
    have ht : dinf (if i.2.2 then y else y + unit n i.2.1) x ≤ 2 := by
      split <;> first | exact hy' | exact dinf_add_succ hy
    have hs : dinf (if i.2.2 then z else z + unit m i.2.1) z ≤ 2 := by
      split <;> first | exact hz | exact (dinf_add_unit ..).trans (by decide)
    have hν := H i.2.1 y hy'
    have jν := J i.2.1 z hz
    have hu := dinf_add_succ (μ := i.1) hy
    have hv : dinf (z + unit m i.1) z ≤ 2 := (dinf_add_unit ..).trans (by decide)
    exact norm_hessCommCoeff_apply_sub_le (U := U) (V := V) (A := A) (B := B) i x rfl z
      hν.1 jν.1 (H _ _ hy').2.1 hν.2.1 (J _ _ hz).2.1 jν.2.1
      hν.2.2.2 (H _ _ hu).2.2.2 (H _ _ ht).2.2.2
      jν.2.2.2 (J _ _ hv).2.2.2 (J _ _ hs).2.2.2
      (D _ _ _ hy' hz) (D _ _ _ hu hv) (D _ _ _ ht hs) (by linarith) Z
  · have hy' : dinf x x ≤ 2 := by simp
    have hw' := hw.trans (show 1 ≤ 2 by decide)
    have hp : dinf (x - unit n i.shift.ν) x ≤ 2 := (dinf_sub_unit ..).trans (by decide)
    have hq := dinf_sub_succ (μ := i.shift.ν) hw
    exact i.norm_gradientCoeff_sub_apply_le (U := U) (V := V) (A := A) (B := B) x z
      ha hb hMη (H _ _ hp).1 (J _ _ hq).1 (H _ _ hy').2.2 (H _ _ hp).2.2
      (J _ _ hw').2.2 (J _ _ hq).2.2 (H _ _ hp).2.1 (J _ _ hq).2.1
      (D _ _ _ hy' hw') (D _ _ _ hp hq) (by
        linarith only [hMη, mul_le_mul_of_nonneg_right haM hM,
          mul_le_mul_of_nonneg_right hbM hM]) Z

/-- Covariance of the plaquette average in Supplement `eq:two-form-average`. -/
private theorem Q2step_gauge {h k j : ℕ} (U : Config N (nn h m k j))
    (u : Site (nn h m k j) → GLN) (F : Form2 N (nn h m k j)) (μ κ : Fin 4)
    (y : Site (nn h m k (j + 1))) :
    Q2step h m k j (U.gauge u) (AdF2 u F) μ κ y =
      Ad (u (up h m k j y)) (Q2step h m k j U F μ κ y) := by
  have e (x z) : uG (U.gauge u) x h z = u x * uG U x h z * (u z)⁻¹ := by
    have hc := chain_endpt_stair x (AxialReference.rep x h z) [0, 1, 2, 3] 0
    rw [ofs_zero, zero_add, offs_perm _ (List.Perm.refl _), StraightExtension.ofs_rep] at hc
    rw [uG, uG, RegularAverages.hol_gauge U u _ x hc.1, hc.2]
  simp only [Q2step_apply, meanTransport, AdF2, e, Ad_gauge, Ad_smul, Ad_sum]

variable {h k : ℕ}
local notation "Fine" => nn h m (k + 1) 0
local notation "Coarse" => nn h m (k + 1) 1
local notation "L" => (2 * h + 1 : ℕ)
local notation "base" => up h m (k + 1) 0

/-- Supplement `lem:two-lattice-products` for either family of 24 triples in the flat gauge.
The coefficient and curvature bounds are unscaled. Only values in the lift window enter. -/
private theorem tensor_on_window (hG : G.LieInput) (hh : 1 ≤ h)
    (e : Coarse = n) (first : Bool) (S : Set (Site Coarse)) {a b M D η r K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hM : 0 ≤ M) (hD : 0 ≤ D) (hr : 0 ≤ r) (hrη : r ≤ η)
    (haM : a * M ≤ η) (hbM : b * M ≤ η)
    (U : Config N n) (V : Config N Fine) (A : Form1 N n) (B : Form1 N Fine)
    (F : Form2 N n) (R : Form2 N Fine) (hV : IsGField G V)
    (H : ∀ y ∈ S, ∀ κ x, dinf x (Site.cast e y) ≤ 2 →
      U κ x ∈ G.carrier ∧ ‖(U κ x : Mat) - 1‖ ≤ η ∧ A κ x ∈ G.lie ∧ ‖A κ x‖ ≤ M)
    (J : ∀ y ∈ S, ∀ κ z, dinf z (base y) ≤ 8 * L →
      ‖(V κ z : Mat) - 1‖ ≤ r / L ∧ B κ z ∈ G.lie ∧ ‖B κ z‖ ≤ M)
    (E : ∀ y ∈ S, ∀ κ x z, dinf x (Site.cast e y) ≤ 2 → dinf z (base y) ≤ 8 * L →
      ‖B κ z - A κ x‖ ≤ M * η)
    (hR : ∀ μ κ z, PlaqIn (liftWindow S) μ κ z → R μ κ z ∈ G.lie ∧ ‖R μ κ z‖ ≤ D)
    (hF : ∀ y ∈ S, ∀ μ κ w, dinf w y ≤ 1 → F μ κ (Site.cast e w) ∈ G.lie ∧
      ‖F μ κ (Site.cast e w) - Q2step h m (k + 1) 0 V R μ κ w‖ ≤ 10 * η * D)
    (hT : IsNearTranspose (straightLiftWeight (Nat.succ_pos k))
      (straightLiftT V (Nat.succ_pos k) ⊤) (G.lieSubmodule hG) (fun _ ↦ S) K r) :
    ∃ (Y : Form2 N n) (p : Form1 N n),
      (∀ ρ μ x, Y ρ μ x ∈ G.lie ∧
        ‖Y ρ μ x‖ ≤ 24 * (13 ^ 4 * (2 * (L : ℝ) + 1) * (6 * M * D) * a)) ∧
      ∀ μ y, y ∈ S →
        straightLiftT V (Nat.succ_pos k) ⊤ (bondProduct (coeff first b V B) R) μ y -
          bondProduct (coeff first a U A) F μ (Site.cast e y) =
            Ds1 a 1 (fun ρ ↦ Y ρ μ) (Site.cast e y) + p μ (Site.cast e y) ∧
        p μ (Site.cast e y) ∈ G.lie ∧
          ‖p μ (Site.cast e y)‖ ≤ 24 * (6 * M * D) * (2 * (10 * η) + (K + 8) * r) := by
  subst n
  have hη := hr.trans hrη
  have hd (i : GradientIndex) (y : Site Coarse) : dinf (ofs y i.shift.d) y ≤ 1 :=
    GridMaps.dinf_ofs_self_le y (by simpa using i.shift.bound)
  have hup (i : GradientIndex) (y : Site Coarse) :
      dinf (base (ofs y i.shift.d)) (base y) ≤ L :=
    (dinf_up_le (Nat.succ_pos k) _ _).trans (mul_le_of_le_one_right (by omega) (hd i y))
  have hbox (i : GradientIndex) (y : Site Coarse) {z}
      (hz : z ∈ boxR (base (ofs y i.shift.d)) (loD h) (hiD h i.shift.ν i.shift.κ)) :
      dinf z (base y) ≤ 5 * h + 2 := by
    refine (dinf_triangle _ _ _).trans ((add_le_add
      (dinf_le_of_mem_boxR_of_bounds (d := 3 * h + 1) hz ?_) (hup i y)).trans (by omega))
    simp only [loD, hiD]
    intro σ
    split <;> omega
  have hwin {y} (hy : y ∈ S) (μ κ) {z} (hz : dinf z (base y) ≤ 9 * h + 4) :
      PlaqIn (liftWindow S) μ κ z :=
    ⟨⟨y, hy, by omega⟩, ⟨y, hy, (dinf_add_succ hz).trans (by omega)⟩,
     ⟨y, hy, (dinf_add_succ hz).trans (by omega)⟩,
     ⟨y, hy, (dinf_add_succ (dinf_add_succ hz)).trans (by omega)⟩⟩
  let c := coeff first a U A
  let d := coeff first b V B
  refine Exists.elim (exists_localFormProduct_tensor (N := N) (h := h) (m := m)
    (k := k + 1) (j := 0) (V := G.lieSubmodule hG) (C := 6 * M) (D := D) (η := 10 * η)
    (Nat.succ_pos k) (isUnitStencil_straightLiftWeight h m (Nat.succ_pos k)) ha hr
    (by positivity) hD (by positivity) GradientIndex.shift (fun _ ↦ S)
    (fun i x ↦ (c i.1 i.2.1 x i.2.2).toLinearMap.restrictScalars ℝ)
    (fun i ↦ {x | ofs x i.shift.d ∈ liftWindow S}.indicator
      (fun x ↦ (d i.1 i.2.1 x i.2.2).toLinearMap.restrictScalars ℝ))
    F (interiorPlaq (liftWindow S) R) hV.gauge ?_ ?_ ?_ ?_ ?_ ?_
    (straightLiftT V (Nat.succ_pos k) ⊤) K hT) ?_
  · intro i y hy κ z hz
    exact (J y hy κ z ((hbox i y hz.1).trans (by omega))).1
  · intro i z
    by_cases hz : PlaqIn (liftWindow S) i.shift.ν i.shift.κ z
    · rw [interiorPlaq_apply_of_plaqIn R hz]
      exact hR _ _ _ hz
    · rw [interiorPlaq, Set.indicator_of_notMem
        (s := {x | PlaqIn (liftWindow S) i.shift.ν i.shift.κ x}) hz, norm_zero]
      exact ⟨G.zero_mem_lie, hD⟩
  · intro i y hy
    rw [Q2step_apply_congr V (F' := R) fun w hw ↦ interiorPlaq_apply_of_plaqIn R
      (hwin hy _ _ ((dinf_triangle _ _ _).trans ((add_le_add
        (GridMaps.dinf_ofs_self_le _ (B := 5 * h) (by exact_mod_cast hw))
        (hup i y)).trans (by omega))))]
    exact hF y hy _ _ _ (hd i y)
  · intro i y hy Z hZ
    exact coeff_bound hG first ha hM (U := U) (A := A) i y (fun κ x hx ↦
      ⟨(H y hy κ x hx).1, (H y hy κ x hx).2.2⟩) hZ
  · intro i x Z hZ
    by_cases hx : ofs x i.shift.d ∈ liftWindow S
    · rw [Set.indicator_of_mem (s := {x | ofs x i.shift.d ∈ liftWindow S}) hx]
      obtain ⟨y, hy, hz⟩ := hx
      refine coeff_bound hG first hb hM (U := V) (A := B) i x (fun κ w hw ↦
        ⟨hV _ _, (J y hy κ w ?_).2⟩) hZ
      have := (dinf_triangle x _ _).trans (add_le_add
        ((dinf_comm ..).trans_le (GridMaps.dinf_ofs_self_le x (B := 1)
          (by simpa using i.shift.bound))) hz)
      exact (dinf_triangle _ _ _).trans ((add_le_add hw this).trans (by omega))
    · rw [Set.indicator_of_notMem (s := {x | ofs x i.shift.d ∈ liftWindow S}) hx,
        LinearMap.zero_apply, norm_zero]
      exact ⟨G.zero_mem_lie, by positivity⟩
  · intro i y hy z hz Z _
    have hz' := hbox i y hz.1
    have hw {w} (h : dinf w z ≤ 2) : dinf w (base y) ≤ 8 * L :=
      (dinf_triangle _ _ _).trans ((add_le_add h hz').trans (by omega))
    rw [Set.indicator_of_mem (s := {x | ofs x i.shift.d ∈ liftWindow S}) (by
      rw [Set.mem_ofPred_eq, ofs_ofs, neg_add_cancel, ofs_zero]
      exact ⟨y, hy, by omega⟩)]
    refine coeff_sub_bound first ha hb hM hη haM hbM (U := U) (V := V) (A := A)
      (B := B) i y z ?_ ?_ (fun κ x w hx h ↦ E y hy κ x w hx (hw h)) Z
    · intro κ x hx
      obtain ⟨hu, he, hm, hn⟩ := H y hy κ x hx
      exact ⟨G.unitary _ hu, norm_AdL_sub_one_le (G.unitary _ hu) he, hm.1, hn⟩
    · intro κ w h
      obtain ⟨he, hm, hn⟩ := J y hy κ w (hw h)
      have hv := G.unitary _ (hV κ w)
      exact ⟨hv, norm_AdL_sub_one_le hv (he.trans ((div_le_self hr
        (by exact_mod_cast Nat.le_add_left 1 (2 * _))).trans hrη)), hm.1, hn⟩
  · rintro Y ⟨p, hY, hp⟩
    rw [card_gradientIndex] at hY hp
    refine ⟨Y, p, hY, fun μ y hy ↦ ?_⟩
    obtain ⟨he, hm, hn⟩ := hp μ y hy
    refine ⟨(congrArg₂ (· - ·) ?_ (congrFun (congrFun
      (bondProduct_eq_localFormProduct c F) μ) y)).trans he, hm, hn⟩
    refine straightLiftT_congr_form (k := k + 1) (j := 0) (Nat.succ_pos k) V y
      (fun κ b hb ↦ ?_) μ
    rw [bondProduct_eq_localFormProduct]
    refine (localFormProduct_indicator fun i _ ↦ hwin hy _ _ ?_).symm
    exact (dinf_triangle _ _ _).trans ((add_le_add
      (GridMaps.dinf_ofs_self_le b (B := 1) (by simpa using i.shift.bound)) hb).trans (by omega))

end LocalProducts

open DirectAction RetainedSmallField LatticeKappa

/-- One of the local products in Supplement `prop:two-run-gradients`. The two fields in
the coefficient have size `M` and discrepancy `M η` in the flat gauge. The curvature data
are controlled separately by `ρ`. The background case takes `X = 0`. -/
private theorem exists_tensor_product (hG : G.LieInput) (ν : TwoRunNumbers)
    (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν)
      {Yc : Set (Tor (ellT T.A.L T.A.mT))} {σ : Finset (Tor (ellT T.A.L T.A.mT))}
      {s : Tor (ellT T.A.L T.A.mT) → ℂ}, T.IsParameter Yc σ s →
      ∀ x₀, (∃ p ∈ T.zB Yc σ, dist (T.A.ef x₀) p ≤ T.spacing) →
      ∀ {δ ρ M η : ℝ} {u}, T.IsFlatGauge x₀ (3 * T.spacing) δ u → δ ≤ c →
      T.α ≤ ρ → ρ ≤ c → 0 ≤ M → M ≤ 1 → a0 T.A / T.spacing ≤ η →
      ∀ (first : Bool) (A W : Form1 N (SequenceAverages.N0 T.A))
        (B X : Form1 N (SequenceAverages.N0 T.shift.fine)),
      (∀ x, dist (T.A.ef x) (T.A.ef x₀) ≤ 2 * T.spacing →
        T.HasNearFields u A B x M (M * η) ∧ ∀ κ, W κ x ∈ G.lie) →
      W = firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
        (aC T.shift.fine) X →
      (∀ κ z, X κ z ∈ G.lie) →
      (∀ κ l z, T.spacing * ‖X κ z‖ +
        T.spacing ^ 2 * ‖Dfw (aC T.shift.fine) T.quadB.U l (X κ) z‖ ≤ ρ) →
      ∃ Y p, T.IsTensorFormNear
        (firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
          (bondProduct (coeff first (a0 T.shift.fine) T.quadB.U B)
            (curv (aC T.shift.fine) hG (expMul (aC T.shift.fine) X T.quadB.U))) -
         bondProduct (coeff first (a0 T.A) T.quadA.U A)
            (curv (aC T.A) hG (expMul (aC T.A) W T.quadA.U)))
        (u ∘ T.fineBase) Y p x₀ (7 / 4 * T.spacing) 1 (C * M * ρ) η := by
  rcases isEmpty_or_nonempty (TwoRunStep hG ν) with h | ⟨⟨T₀⟩⟩
  · exact ⟨1, one_pos, 0, le_rfl, fun T ↦ (h.false T).elim⟩
  have hh₀ : 1 ≤ (ν.L - 1) / 2 := by have := T₀.twelve_le_L; rw [T₀.L_eq] at this; omega
  obtain ⟨c₁, J, hc₁, hJ, HF⟩ :=
    exists_sq_mul_norm_curv_firstMovedField_sub_Q2step_le hG hGc _ hh₀
  obtain ⟨c₂, K, hc₂, hK, HT⟩ :=
    exists_isNearTranspose_straightLiftT_of_plaqBoundHS ((ν.L - 1) / 2) G hGc
  obtain ⟨c₃, hc₃, HG⟩ := exists_torusLiftT_gauge_of_isFlatGauge hG ν
  let D := 5 * Real.sqrt N + J
  have hD : 0 ≤ D := by unfold D; positivity
  let P := max (13 ^ 4 * (2 * (ν.L : ℝ) + 1)) (28 + K)
  have hP : 0 ≤ P := le_trans (by positivity) (le_max_right _ _)
  refine ⟨min (min c₁ c₂) (min c₃ 1), by positivity, 24 * P * (6 * D), by positivity, ?_⟩
  intro T Yc σ s hpar x₀ hx₀ δ ρ M η u hf hδ hαρ hc hM hM₁ hη first A W B X H hW hX hgrad
  obtain ⟨p₀, hp, hd⟩ := hx₀
  have ht := T.spacing_pos
  have ha := a0_pos T.A
  have hb := a0_pos T.shift.fine
  have hρ := T.α_nonneg.trans hαρ
  have hq := (div_pos ha ht).le
  have h13 := T.thirteen_mul_a0_le_spacing
  obtain ⟨⟨hr₁, hr₂⟩, -, hr⟩ := by simpa only [le_min_iff] using hc
  obtain ⟨-, hg, hδ₁⟩ := by simpa only [le_min_iff] using hδ
  have hh : 1 ≤ hS T.A := by simpa only [hS, T.L_eq] using hh₀
  have hL : 2 * hS T.A + 1 = T.A.L := (L_eq T.A).symm
  have hab : ((2 * hS T.A + 1 : ℕ) : ℝ) * a0 T.shift.fine = a0 T.A := by
    rw [hL, T.shift.a0_eq_mul_a0_fine]
  rw [← show hS T.A = (ν.L - 1) / 2 by rw [hS, T.L_eq]] at HF HT
  let e := nn_succ_succ (hS T.A) T.A.mT T.A.k 0
  let S := {y | dist (T.A.ef (Site.cast e y)) (T.A.ef x₀) ≤ 7 / 4 * T.spacing}
  let v := u ∘ T.fineBase
  -- Leave two coarse steps for the coefficients and eight for the fine sites.
  have nearA {y} (hy : y ∈ S) {x} (hx : dinf x (Site.cast e y) ≤ 2) :
      dist (T.A.ef x) (T.A.ef x₀) ≤ 2 * T.spacing := by
    refine (dist_triangle _ (T.A.ef (Site.cast e y)) _).trans ?_
    rw [dist_ef_eq]
    have h : (dinf x (Site.cast e y) : ℝ) ≤ 2 := by exact_mod_cast hx
    change dist _ _ ≤ 7 / 4 * T.spacing at hy
    linarith only [mul_le_mul_of_nonneg_right h ha.le, h13, ht, hy]
  have nearB {y} {z} (hz : dinf z (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) ≤
      8 * (2 * hS T.A + 1)) :
      dist (T.shift.fine.ef z) (T.A.ef (Site.cast e y)) ≤ 8 * a0 T.A := by
    refine (T.shift.dist_fine_ef_ef_cast z y).trans_le ?_
    rw [← hab, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz) hb.le
  have near {z} (hz : z ∈ liftWindow (h := hS T.A) (m := T.A.mT) (k := T.A.k) S) :
      dist (T.shift.fine.ef z) (T.A.ef x₀) ≤ 3 * T.spacing := by
    obtain ⟨y, hy, hz⟩ := hz
    refine (dist_triangle _ (T.A.ef (Site.cast e y)) _).trans ?_
    linarith only [h13, ht, nearB (hz.trans (by omega)), nearA hy (x := Site.cast e y) (by simp)]
  have hplaq (μ κ z) (hz : z ∈ liftWindow (h := hS T.A) (m := T.A.mT) (k := T.A.k) S) :
      hs ((plaq T.quadB.U μ κ z : Mat) - 1) ≤
        ρ * (a0 T.shift.fine / T.spacing) ^ 2 := by
    have hm {w} (hw : dinf w z ≤ 2) : T.shift.fine.ef w ∈ T.Y := by
      refine hpar.fine_mem_of_dist_zB hp ((dist_triangle _ (T.shift.fine.ef z) _).trans ?_)
      have eq := dist_ef_eq (S := T.shift.fine) w z
      have hw' : (dinf w z : ℝ) ≤ 2 := by exact_mod_cast hw
      refine (add_le_add (eq.trans_le (mul_le_mul_of_nonneg_right hw' hb.le))
        ((dist_triangle _ _ _).trans (add_le_add (near hz) hd))).trans ?_
      linarith only [T.a0_fine_le_spacing, ht]
    exact (T.curvature μ κ z ⟨hm (by simp), hm ((dinf_add_unit ..).trans (by decide)),
      hm ((dinf_add_unit ..).trans (by decide)), hm (dinf_add_succ (dinf_add_unit ..))⟩).trans
      (mul_le_mul_of_nonneg_right hαρ (sq_nonneg _))
  have hV : IsGField G (T.quadB.U.gauge u) := fun κ z ↦
    G.carrier.mul_mem (G.carrier.mul_mem (hf.mem _) (T.gauge _ _)) (G.carrier.inv_mem (hf.mem _))
  have hlink {z} (hz : dist (T.shift.fine.ef z) (T.A.ef x₀) ≤ 3 * T.spacing) (κ) :
      ‖(T.quadB.U.gauge u κ z : Mat) - 1‖ ≤
        a0 T.A / T.spacing / ((2 * hS T.A + 1 : ℕ) : ℝ) := by
    refine (hf.fine κ z hz).trans ((mul_le_of_le_one_left (by positivity) hδ₁).trans_eq ?_)
    rw [← hab]
    field_simp
  have htrans := HT (m := T.A.mT) (j := 0) (k := T.A.k + 1) (Nat.succ_pos _)
    (four_mul_add_four_le_nn hh T.A.one_le_mT (Nat.succ_pos _)) _ S hq
    (fun y hy κ z hz _ ↦ ⟨hV κ z, hlink (near ⟨y, hy, mem_siteBox.1 hz⟩) κ⟩)
    (fun y hy μ κ z hz ↦ by
      refine (hs_plaq_gauge_sub_one (hf.mem z) T.quadB.U μ κ).trans_le ?_
      exact (hplaq μ κ z ⟨y, hy, mem_siteBox.1 hz.1⟩).trans ((mul_le_of_le_one_right hρ
        (pow_le_one₀ (by positivity) ((div_le_one ht).2 T.a0_fine_le_spacing))).trans hr₂))
    (G.lieSubmodule hG) (Or.inl rfl)
  have haM : a0 T.A * (M / T.spacing) ≤ η := by
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right ha.le hM₁) ht.le).trans hη
  have hbM : a0 T.shift.fine * (M / T.spacing) ≤ η := by
    refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans haM
    rw [← hab]
    exact le_mul_of_one_le_left hb.le (by exact_mod_cast Nat.le_add_left 1 (2 * hS T.A))
  refine Exists.elim (tensor_on_window hG hh e first S ha hb (by positivity)
    (D := D * ρ / T.spacing ^ 2) (by positivity) hq hη haM hbM (T.quadA.U.gauge v)
    (T.quadB.U.gauge u) (AdF1 v A) (AdF1 u B)
    (AdF2 v (curv (aC T.A) hG (expMul (aC T.A) W T.quadA.U)))
    (AdF2 u (curv (aC T.shift.fine) hG (expMul (aC T.shift.fine) X T.quadB.U)))
    hV ?_ ?_ ?_ ?_ ?_ htrans) ?_
  · intro y hy κ x hx
    have h := (H x (nearA hy hx)).1
    obtain ⟨hu, he⟩ := hf.coarse κ x (by linarith only [ht, nearA hy hx])
    refine ⟨hu, he.trans ((mul_le_of_le_one_left hq hδ₁).trans hη),
      G.Ad_mem_lie (hf.mem _) (h.memA κ), ?_⟩
    refine (SupportCont.opNorm_Ad_unitary (G.unitary _ (hf.mem (T.fineBase x))) _).trans_le ?_
    exact (le_div_iff₀' ht).2 (h.norm_formA_le κ)
  · intro y hy κ z hz
    have hx := nearA hy (x := Site.cast e y) (by simp)
    have h := (H _ hx).1
    have hd' := nearB hz
    refine ⟨hlink ((dist_triangle _ _ _).trans (by linarith only [ht, h13, add_le_add hd' hx])) κ,
      G.Ad_mem_lie (hf.mem z) (h.memB κ z (by linarith)), ?_⟩
    refine (SupportCont.opNorm_Ad_unitary (G.unitary _ (hf.mem z)) (B κ z)).trans_le ?_
    exact (le_div_iff₀' ht).2 (h.norm_formB_le κ z (by linarith))
  · intro y hy κ x z hx hz
    rw [norm_sub_rev, div_mul_eq_mul_div, le_div_iff₀' ht]
    apply (H x (nearA hy hx)).1.dist_le
    refine (dist_triangle _ (T.A.ef (Site.cast e y)) _).trans ?_
    rw [dist_comm (T.A.ef (Site.cast e y)), dist_ef_eq]
    have h : (dinf x (Site.cast e y) : ℝ) ≤ 2 := by exact_mod_cast hx
    linarith only [nearB hz, mul_le_mul_of_nonneg_right h ha.le]
  · -- The fine curvature is bounded on the lift window.
    intro μ κ z hz
    have hVX : IsGField G (expMul (aC T.shift.fine) X T.quadB.U) :=
      fun i w ↦ G.carrier.mul_mem ((hX i w).2 _) (T.gauge i w)
    have hR := curv_mem_lie hG (a0 T.shift.fine) hVX μ κ z
    refine ⟨G.Ad_mem_lie (hf.mem z) hR, ?_⟩
    refine (SupportCont.opNorm_Ad_unitary (G.unitary _ (hf.mem z)) _).trans_le
      ((norm_curv_le_hs (aC T.shift.fine) hG hVX.gauge μ κ z).trans ?_)
    have hx := plaqBoundHS_expMul T.gauge hX hb ht hr hplaq
      (fun κ l z _ ↦ hgrad κ l z) μ κ z hz
    rw [aC, Complex.norm_real, Real.norm_of_nonneg hb.le]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx
      (Real.sqrt_nonneg N)) (sq_nonneg _)).trans
    calc
      _ = 5 * Real.sqrt N * ρ / T.spacing ^ 2 := by field_simp
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hJ
  · -- Compare the curvatures before changing gauge.
    intro y hy μ κ w hw
    have hw' := (dinf_cast e w y).trans_le hw
    constructor
    · change Ad (v _) _ ∈ G.lie
      rw [← curv_gauge_apply _ hG _ v μ κ (show v (Site.cast e w) ∈ G.carrier from hf.mem _),
        ← expMul_gauge']
      apply curv_mem_lie_of_plaqBond hG (a0 T.A)
      intro l x hx
      have hx' : dinf x (Site.cast e y) ≤ 2 := by
        rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          first | exact hw'.trans (by decide) | exact dinf_add_succ hw'
      have hd' := nearA hy hx'
      exact G.unitary _ (G.carrier.mul_mem
        ((G.Ad_mem_lie (hf.mem (T.fineBase x)) ((H x hd').2 l)).2 (a0 T.A))
        (hf.coarse l x (by linarith)).1)
    · have hu := (dinf_up_le (h := hS T.A) (m := T.A.mT) (Nat.succ_pos T.A.k) w y).trans
        (mul_le_of_le_one_right (by omega) hw)
      have h := HF (m := T.A.mT) (k := T.A.k) (by have := T.A.one_le_mT; omega)
        T.quadB.U T.gauge X hX hb (hab.trans_le T.a0_le_spacing) hρ hr₁ w μ κ
        (fun i j z hz ↦ hplaq i j z ⟨y, hy,
          (dinf_triangle _ _ _).trans ((add_le_add hz hu).trans (by omega))⟩)
        (fun i j z _ ↦ hgrad i j z)
      rw [hab] at h
      erw [Q2step_gauge, AdF2, show v (Site.cast e w) = _ from congrArg u (T.fineBase_cast w),
        ← Ad_sub, SupportCont.opNorm_Ad_unitary (G.unitary _ (hf.mem _)), hW,
        ← mul_div_assoc]
      apply (le_div_iff₀' (by positivity : 0 < T.spacing ^ 2)).2
      refine h.trans ?_
      have hJ' : J ≤ D := le_add_of_nonneg_left (by positivity)
      have hη' : a0 T.A / T.spacing ≤ 10 * η := by linarith only [hq, hη]
      rw [mul_comm (10 * η), sq, ← mul_assoc J, mul_assoc (J * ρ)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hJ' hρ)
        ((mul_le_of_le_one_left hq hr).trans hη') (by positivity) (by positivity)
  · -- Convert back to the two runs and restore the powers of the spacing.
    rintro Y ⟨p, hY, he⟩
    erw [T.shift.firstFormLiftT_eq]
    have hp' (μ x) (hx : dist (T.A.ef x) (T.A.ef x₀) ≤ 7 / 4 * T.spacing) :
        p μ x ∈ G.lie ∧ ‖p μ x‖ ≤ 24 * (6 * (M / T.spacing) * (D * ρ / T.spacing ^ 2)) *
          (2 * (10 * η) + (K + 8) * (a0 T.A / T.spacing)) := by
      obtain ⟨y, rfl⟩ := Site.cast_surjective e x
      exact (he μ y hx).2
    refine ⟨Y, p, fun _ ↦ hf.mem _, fun κ x hx ↦ ?_,
      fun i μ x ↦ G.lie_subset_lieC (hY i μ x).1, ?_,
      fun μ x hx ↦ G.lie_subset_lieC (hp' μ x hx).1, ?_, ?_⟩
    · obtain ⟨hm, hn⟩ := hf.coarse κ x (by linarith)
      exact ⟨hm, hn.trans (mul_le_mul_of_nonneg_right hδ₁ hq)⟩
    · intro i μ x
      have h := (hY i μ x).2
      rw [hL, T.L_eq] at h
      apply (mul_le_mul_of_nonneg_left h (pow_nonneg ht.le 3)).trans
      have hle : 13 ^ 4 * (2 * (ν.L : ℝ) + 1) ≤ P := le_max_left _ _
      field_simp
      linarith only [mul_le_mul_of_nonneg_right hle (show 0 ≤ M * D * ρ by positivity)]
    · intro μ x hx
      have hη' := hq.trans hη
      have he' : 2 * (10 * η) + (K + 8) * (a0 T.A / T.spacing) ≤ P * η := by
        linarith only [mul_le_mul_of_nonneg_left hη (show 0 ≤ K + 8 by positivity),
          mul_le_mul_of_nonneg_right (show 28 + K ≤ P from le_max_right _ _) hη']
      apply (mul_le_mul_of_nonneg_left ((hp' μ x hx).2.trans
        (mul_le_mul_of_nonneg_left he' (by positivity))) (pow_nonneg ht.le 3)).trans_eq
      field_simp
    · intro μ x hx
      obtain ⟨y, rfl⟩ := Site.cast_surjective e x
      have h := (he μ y hx).1
      have hg' := HG T x₀ hf hg (Site.cast e y) (by linarith only [hx, h13, ht])
      rw [Pi.sub_apply, Pi.sub_apply, Ad_sub]
      refine (congrArg₂ (· - ·) ((hg' _ μ).symm.trans ?_) ?_).trans h
      · refine (congrArg (fun g ↦ T.shift.torusLiftT _ g μ (Site.cast e y))
          (product_gauge first (a0 T.shift.fine) T.quadB.U B _ u).symm).trans ?_
        exact T.shift.torusLiftT_apply_cast _ _ _ _
      · exact (congrFun (congrFun (product_gauge first (a0 T.A) T.quadA.U A _ v) μ) _).symm

/-- Subtraction in one gauge in Supplement `eq:tensor-form`. The two value errors
may have different gains. -/
private theorem IsTensorFormNear.sub {T : TwoRunStep hG ν} {v x₀ R δ B η η' g g' Y Y' p p'}
    (h : T.IsTensorFormNear g v Y p x₀ R δ B η)
    (h' : T.IsTensorFormNear g' v Y' p' x₀ R δ B η') (hB : 0 ≤ B)
    (hη : 0 ≤ η) (hle : η ≤ η') :
    T.IsTensorFormNear g v Y p x₀ R δ (2 * B) η ∧
    T.IsTensorFormNear (g - g') v (Y - Y') (p - p') x₀ R δ (2 * B) η' := by
  have a := a0_pos T.A
  have hb : B ≤ 2 * B := by linarith
  have sub {Z Z' : Mat} {d : ℝ} (hz : T.spacing ^ 3 * ‖Z‖ ≤ B * d)
      (hz' : T.spacing ^ 3 * ‖Z'‖ ≤ B * d) : T.spacing ^ 3 * ‖Z - Z'‖ ≤ 2 * B * d := by
    apply (mul_le_mul_of_nonneg_left (norm_sub_le Z Z') (pow_nonneg T.spacing_pos.le 3)).trans
    rw [mul_add, mul_assoc, two_mul]
    exact add_le_add hz hz'
  refine ⟨{ h with
    tensor_le := fun i μ x ↦ (h.tensor_le i μ x).trans (mul_le_mul_of_nonneg_right hb a.le)
    value_le := fun μ x hx ↦ (h.value_le μ x hx).trans (mul_le_mul_of_nonneg_right hb hη) },
    h.mem, h.flat, fun i μ x ↦ (G.lieCSubmodule hG).sub_mem
      (h.tensor_mem i μ x) (h'.tensor_mem i μ x),
    fun i μ x ↦ sub (h.tensor_le i μ x) (h'.tensor_le i μ x),
    fun μ x hx ↦ (G.lieCSubmodule hG).sub_mem (h.value_mem μ x hx) (h'.value_mem μ x hx),
    fun μ x hx ↦ sub ((h.value_le μ x hx).trans (mul_le_mul_of_nonneg_left hle hB))
      (h'.value_le μ x hx), ?_⟩
  intro μ x hx
  rw [Pi.sub_apply, Pi.sub_apply, Ad_sub, h.eq μ x hx, h'.eq μ x hx, add_sub_add_comm]
  exact congrArg (· + (p μ x - p' μ x)) (congrFun (map_sub
    (SequenceOperators.Ds1L (aC T.A) 1) (fun ρ ↦ Y ρ μ) (fun ρ ↦ Y' ρ μ)) x).symm

variable (hG) in
/-- The local products of Supplement `prop:two-run-gradients` satisfy `eq:tensor-form` on
balls near `Z^B(σ)`. The first product alone has the smaller value error. Linearising numbers
and operator closeness are assumed here (expected from `def:two-run-step` and
`lem:two-run-parameter-operators`). -/
theorem exists_isTensorFormNear_productDefect (hGc : IsClosed G.mats)
    (hν : ν.IsLinearising hG) {D : ℝ} (hD : 0 ≤ D) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      T.HasCloseOperators Yc σ s (D * T.ε) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lie) →
        T.normB A' ≤ c →
      ∀ x₀, (∃ p ∈ T.zB Yc σ, dist (T.A.ef x₀) p ≤ T.spacing) →
      ∃ v, (∃ Υ q, T.IsTensorFormNear (T.firstProductDefect Yc σ s A') v Υ q x₀
          (7 / 4 * T.spacing) 1 (C * T.normB A' * (T.α + T.normB A')) (a0 T.A / T.spacing)) ∧
        ∃ Υ q, T.IsTensorFormNear (T.productDefect Yc σ s A') v Υ q x₀
          (7 / 4 * T.spacing) 1 (C * T.normB A' * (T.α + T.normB A'))
          (a0 T.A / T.spacing + T.ε * T.normB A') := by
  obtain ⟨c₁, hc₁, F, hF, H₁⟩ := exists_isFlatGauge hG ν hGc
  obtain ⟨c₂, hc₂, M, hM, H₂⟩ := exists_hasNearFields hG hGc hν hD
  obtain ⟨c₃, hc₃, C, hC, H₃⟩ := exists_tensor_product hG ν hGc
  obtain ⟨c₄, hc₄, H₄⟩ := exists_unshiftB_mem_lie_and_normB_le hG ν hν
  obtain ⟨c₅, hc₅, H₅⟩ := exists_linearise_unshift_shiftedArgument hG hGc hν
  have hc₆ := averageThreshold_pos G hGc ν.L
  let c := min (min (min c₁ c₂) (min c₄ c₅)) (averageThreshold G hGc ν.L)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨min c (min (min c₂ c₃ / (F + 1)) (min (c₃ / 4) (1 / (M + 1)))),
    by positivity, 4 * C * M, by positivity, ?_⟩
  intro T hα Yc σ s hs him hclose A' hA' hr x₀ hx
  have ha := T.α_nonneg
  have ht := T.spacing_pos
  have hr₀ := T.normB_nonneg A'
  obtain ⟨⟨⟨ha₁, ha₂⟩, ha₄, -⟩, ha₆⟩ := by simpa only [c, le_min_iff] using (le_min_iff.mp hα).1
  obtain ⟨hFα, ha₃, -⟩ := by simpa only [le_min_iff] using (le_min_iff.mp hα).2
  obtain ⟨⟨⟨-, hr₂⟩, hr₄, hr₅⟩, -⟩ := by simpa only [c, le_min_iff] using (le_min_iff.mp hr).1
  obtain ⟨-, hr₃, hMr⟩ := by simpa only [le_min_iff] using (le_min_iff.mp hr).2
  rw [le_div_iff₀' (by positivity)] at hFα hMr
  obtain ⟨hf₂, hf₃⟩ := le_min_iff.mp (show F * T.α ≤ min c₂ c₃ by linarith)
  obtain ⟨u, hf⟩ := H₁ T ha₁ Yc σ s hs x₀ (hx.imp fun _ h ↦ ⟨h.1, by linarith [h.2]⟩)
  have H := H₂ T ha₂ Yc σ s hs him hclose A' hA' hr₂ x₀ hx hf hf₂
  obtain ⟨hX, hXr⟩ := H₄ T ha₄ Yc σ s hs him A' hA' hr₄
  have hw := (H₅ T (T.hasSmallPlaquettes_of_α_le ha₆) Yc σ s hs A'
    (fun μ x ↦ G.lie_subset_lieC (hA' μ x)) ((T.landauValueNorm_le_normB _).trans hr₅)).2
  let ρ := 2 * (T.α + T.normB A')
  have hρ : T.α ≤ ρ := by unfold ρ; linarith
  have hρ₀ := ha.trans hρ
  have Hprod {η : ℝ} := H₃ T hs x₀ hx (η := η) hf hf₃ hρ (by unfold ρ; linarith)
    (mul_nonneg hM hr₀) (by linarith)
  obtain ⟨Y, p, hq⟩ := Hprod le_rfl true _ _ _ _
    (fun x hx ↦ ⟨(H x hx).1, (H x hx).1.memA⟩) hw hX
    (fun i j z ↦ (T.sample_le_normB _ i j z z).trans (by unfold ρ; linarith))
  have hle := le_add_of_nonneg_right (a := a0 T.A / T.spacing) (mul_nonneg T.ε_pos.le hr₀)
  obtain ⟨Y', p', hh⟩ := Hprod hle false _ 0 _ 0
    (fun x hx ↦ ⟨(H x hx).2, fun _ ↦ G.zero_mem_lie⟩)
    (firstMovedField_zero _ _).symm (fun _ _ ↦ G.zero_mem_lie) (by
      intros
      simpa [Dfw, Ad] using hρ₀)
  erw [expMul_zero', expMul_zero'] at hh
  obtain ⟨h, h'⟩ := hq.sub hh (by positivity) (div_nonneg (a0_pos _).le ht.le) hle
  rw [show 2 * (C * (M * T.normB A') * ρ) =
      4 * C * M * T.normB A' * (T.α + T.normB A') by unfold ρ; ring] at h h'
  refine ⟨_, ⟨Y, p, h⟩, Y - Y', p - p', ?_⟩
  unfold productDefect ParameterFamilies.gradientProducts
  erw [map_sub, sub_sub_sub_comm]
  exact h'

end TwoRunStep
end CoreLean.WilsonLoop
