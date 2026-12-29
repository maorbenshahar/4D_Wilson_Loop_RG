module

public import CoreLean.WilsonLoop.Core.MembershipFree

/-!
# Membership of pairs with a free field

## Main statements

* `IsConstructionPair.membership_free` and `IsConstructionFamily.membership_free` give
  kind (iv) of Core `def:evaluation-pairs` at a strictly finer scale over either kind of root.
* `IsEvaluationPair.membership_free` and `IsEvaluationFamily.membership_free` give the
  corresponding statements for the interior sets with their minimiser roots.

## Implementation notes

The field of the move of the parent is zero. The field of the move of the child is the
free field itself. The strict scale inequality gives the bound on the current of the
base separately from the five bounds on the new second entry.

## References

Core `def:evaluation-pairs`(iv), `lem:base-current`(iii), the paragraph after
`cor:membership-free`.
-/

@[expose] public section

open Finset Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {P : PairSpaceParams N C G}
  {R : EvaluationRadii} {β₀ Cα c : ℝ} {Ω Ω' : ℕ → Finset (Site C.size)}
  {i j : ℕ} {X Y : Finset (Site C.size)} {U : SupportField G Y}
  {p : PairOn N Y} {q : PairOn N X} {A B : Form1 N C.size}
  {D : ℕ → Set (Finset (Site C.size))} {ι : Type*} [Finite ι] {F : FormationDomain ι}
  {φ : (ι → ℂ) → PairOn N Y} {χ : (ι → ℂ) → PairOn N X} {H : (ι → ℂ) → Form1 N C.size}
  (hR : R.IsValidForStep P.β β₀ Cα c N C.L) (hj : j < i)
  (hXY : X ⊆ Y) (hX : X ⊆ Ω 0) (hXD : X ∈ D j)
  (hE2 : HasLayerGauges C G P.Br Ω j X (R.scaledBounds P.β j).box
    ((SupportField.restrict X (U.extend 1)).extend 1).toConfig)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Construction

variable {𝓚 : ConstructionClasses C G} {o : ℕ∞} {κ : ConstructionKind}
  (hc : 𝓚.HasRootCurrents P) (hΩ : ∀ l ≤ j, Ω l ⊆ Ω' l) (hκ : κ.IsRoot)

include hR hj hXD hc hΩ hκ

private theorem freeField_stage (hp : IsConstructionPair P D R 𝓚 o κ Ω' i Y p U B)
    (hf : (p.restrict hXY).IsFreeFieldPair C G P.βd (R.ρ₂ i) (R.ρ₀ i / R.CJ) i
      (SupportField.restrict X (U.extend 1)) q A)
    (he : HasExplicitConditions P Ω (R.scaledBounds P.β j) j q
      (SupportField.restrict X (U.extend 1))) :
    IsStage P D R .freeField Ω' Ω i j A B A q (SupportField.restrict X (U.extend 1)) ∧
      HasScaledConditions P Ω R .freeField j q (SupportField.restrict X (U.extend 1)) A := by
  have hlog : IsLogMoveField (C.spacing 0) X A B A := by
    rw [hp.moveField_eq_zero hκ]
    have hA b hb := (hf.field_size.spacing_zero_mul_norm_le b hb).trans
      ((hR.factorField C.k).ρ₂_le hp.le_k)
    refine (isLogMoveField_iff_of_small (C.spacing_pos 0) ?_).2 ?_
    · intro b hb
      simp only [Pi.zero_apply, norm_zero, mul_zero, add_zero]
      exact (hA b hb).trans_lt (by linarith [Real.log_two_gt_d9])
    · intro b hb
      have h := norm_movedForm_sub_sub_le (C.spacing_pos 0) A 0
        ((hA b hb).trans (by norm_num)) (by simp)
      symm
      simpa [sub_eq_zero] using h
  have hbase : R.IsValidForBaseCurrent P.β C.L C.k :=
    ⟨hR.β_le, by have := hR.le_L; omega, fun a b hab _ ↦
      (hR.valid P.β_pos.le).growth₀ a b hab⟩
  have hs : (p.restrict hXY).IsStep P R 𝓚 κ i (SupportField.restrict X (U.extend 1))
      A 0 i .freeField q := .freeField hκ hf
  have hh := ((hs.scaled_iff hp hc hbase hj.le hΩ hXD hlog he).2
    (fun e ↦ (hj.ne e).elim)).2
  refine ⟨⟨⟨hj.le, hΩ, hXD, he.plusBounds_of_scaledBounds⟩, hlog, fun hk ↦ ?_⟩, hh⟩
  exact (hh.2 hk).mono (EvaluationRadii.scaledBounds_leUpTo_plusBounds P.β_pos.le P.β_lt_one.le)

include hX hE2

/-- **The paragraph after Core `cor:membership-free`**. Over either kind of root, a free
field gives a construction of kind (iv) with the scaled bounds also on the base current. -/
theorem IsConstructionPair.membership_free (hp : IsConstructionPair P D R 𝓚 o κ Ω' i Y p U B)
    (hf : (p.restrict hXY).IsFreeFieldPair C G P.βd (R.ρ₂ i) (R.ρ₀ i / R.CJ) i
      (SupportField.restrict X (U.extend 1)) q A) :
    IsConstructionPair P D R 𝓚 o .freeField Ω j X q (SupportField.restrict X (U.extend 1)) A ∧
      HasScaledConditions P Ω R .freeField j q (SupportField.restrict X (U.extend 1)) A := by
  have he := hp.hasExplicitConditions.membership_free hR hp.le_k hj hXY hX hΩ hE2 hf
  obtain ⟨hs, hb⟩ := freeField_stage hR hj hXY hXD hc hΩ hκ hp hf he
  exact ⟨.step A 0 hp hXY (.freeField hκ hf) hs, hb⟩

/-- **Core `def:evaluation-pairs`(iv) along a formation**. The free field and second
entry are families, and all the scaled bounds hold throughout the formation. -/
theorem IsConstructionFamily.membership_free {𝓡 : 𝓚.RealRoots} {B : (ι → ℂ) → Form1 N C.size}
    (hp : IsConstructionFamily P D R 𝓡 F o κ Ω' i Y φ U B p)
    (hH : IsForm1Family G F H)
    (hJ : WilsonLoop.IsFormationFamily id {J : bondsIn X → Mat | ∀ b, J b ∈ G.lie} F
      fun z ↦ (χ z).J)
    (hf : ∀ z ∈ F, ((φ z).restrict hXY).IsFreeFieldPair C G P.βd (R.ρ₂ i) (R.ρ₀ i / R.CJ) i
      (SupportField.restrict X (U.extend 1)) (χ z) (H z)) :
    IsConstructionFamily P D R 𝓡 F o .freeField Ω j X χ (SupportField.restrict X (U.extend 1))
        H ((p.restrict hXY).realStep .freeField) ∧
      ∀ z ∈ F, HasScaledConditions P Ω R .freeField j (χ z)
        (SupportField.restrict X (U.extend 1)) (H z) := by
  have hi := (hp.isConstructionPair F.exists_real.choose_spec.1).le_k
  obtain ⟨hχ, he⟩ := hp.isFormationFamily.membership_free
    (fun _ hz ↦ (hp.isConstructionPair hz).hasExplicitConditions) hR hi hj hXY hX hΩ hE2 hH hJ hf
  have hs z hz := freeField_stage hR hj hXY hXD hc hΩ hκ (hp.isConstructionPair hz)
    (hf z hz) (he z hz)
  have hzero : IsForm0Family G F (fun _ ↦ (0 : Form0 N C.size)) :=
    isFormationFamily_const (S := {f : Form0 N C.size | ∀ x, f x ∈ G.lie})
      (fun _ ↦ G.zero_mem_lie)
  exact ⟨.step H (fun _ ↦ 0) hp hXY hH hzero hH (fun _ ↦ hχ) (fun z hz ↦ .freeField hκ (hf z hz))
    (fun z hz ↦ (hs z hz).1), fun z hz ↦ (hs z hz).2⟩

end Construction

section Interior

variable {ρ : EvaluationRoots C G} (hint : IsInteriorDomain C Ω j X)
include hR hj hX hXD hE2 hint

/-- **Core `cor:membership-free` for the interior sets**. Their kind (iv) uses a
minimiser root for the same label. -/
theorem IsEvaluationPair.membership_free (hp : IsEvaluationPair P Ω D R ρ i Y p U)
    (hr : ρ.IsMinimiserRoot i p U)
    (hf : (p.restrict hXY).IsFreeFieldPair C G P.βd (R.ρ₂ i) (R.ρ₀ i / R.CJ) i
      (SupportField.restrict X (U.extend 1)) q A) :
    IsEvaluationPair P Ω D R ρ j X q (SupportField.restrict X (U.extend 1)) ∧
      HasExplicitConditions P Ω (R.scaledBounds P.β j) j q
        (SupportField.restrict X (U.extend 1)) := by
  have he := hp.hasExplicitConditions.membership_free hR hp.le_k hj hXY hX
    (fun _ _ ↦ Subset.rfl) hE2 hf
  exact ⟨.freeField A hj.le hXY hXD hint hp hr hf he.plusBounds_of_scaledBounds, he⟩

/-- **The interior families of Core `def:evaluation-pairs`(iv)**, with the scaled
bounds on the whole domain of parameters. -/
theorem IsEvaluationFamily.membership_free (hp : IsEvaluationFamily P Ω D R ρ F i Y φ U)
    (hr : ∀ z ∈ F, ρ.IsMinimiserRoot i (φ z) U)
    (hH : IsForm1Family G F H)
    (hJ : WilsonLoop.IsFormationFamily id {J : bondsIn X → Mat | ∀ b, J b ∈ G.lie} F
      fun z ↦ (χ z).J)
    (hf : ∀ z ∈ F, ((φ z).restrict hXY).IsFreeFieldPair C G P.βd (R.ρ₂ i) (R.ρ₀ i / R.CJ) i
      (SupportField.restrict X (U.extend 1)) (χ z) (H z)) :
    IsEvaluationFamily P Ω D R ρ F j X χ (SupportField.restrict X (U.extend 1)) ∧
      ∀ z ∈ F, HasExplicitConditions P Ω (R.scaledBounds P.β j) j (χ z)
        (SupportField.restrict X (U.extend 1)) := by
  obtain ⟨hχ, he⟩ := hp.isFormationFamily.membership_free (fun _ hz ↦ hp.hasExplicitConditions hz)
    hR hp.le_k hj hXY hX (fun _ _ ↦ Subset.rfl) hE2 hH hJ hf
  exact ⟨.freeField H hj.le hXY hXD hint hp hr hH.differentiableOn hH.mem_of_star_eq hχ hf
    (fun z hz ↦ (he z hz).plusBounds_of_scaledBounds), he⟩

end Interior

end CoreLean.WilsonLoop
