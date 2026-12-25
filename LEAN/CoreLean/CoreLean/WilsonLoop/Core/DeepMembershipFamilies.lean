module

public import CoreLean.WilsonLoop.Core.DeepMembership
public import CoreLean.WilsonLoop.Core.PairMoveFamilies

/-!
# Families of pairs with fixed radii on a domain of a finer scale — `prop:deep-membership`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:deep-membership`) states that "the
restriction of a family of such pairs is a family of such pairs": the restriction of a family of
pairs of `𝔈°_m(X̂; ρ̄)` to a domain `X ⊆ X̂` of a finer scale `j < m` is a family of pairs of
`𝔈°_j(X; θρ̄)`, when the radii satisfy `eq:deep-restriction`.  This file proves it for the families
of `Core/EvaluationFamilies.lean`, along the same formation domain, from the restrictions of the
stages of a formation (`PairOn.IsMoveBy.restrict_of_subset`,
`PairOn.IsFreeFieldPair.restrict_of_subset`, `HasExplicitConditions.deepRestrict`), which also give
the pointwise statement `IsEvaluationPair.exists_restrict`, and from the holomorphy and the reality
of the restrictions and of the moves of families (`Core/PairMoveFamilies.lean`).

## Main statements

* `CoreLean.WilsonLoop.IsEvaluationFamily.exists_restrict`: **`prop:deep-membership`** for the
  families of the pairs.
* `CoreLean.WilsonLoop.exists_mem_scaledEvaluationFamilyPairs_restrict`: for the sets of the
  pairs of the families.

## Implementation notes

* As in `IsEvaluationPair.exists_restrict`, the moved pairs of the restricted family agree with the
  restrictions of the moved pairs at the interior bonds only, where the Core defines their second
  entries; the statement is up to the second entry at the other bonds.  The restricted family of a
  move is the family of the moves of the restrictions, by the same holomorphic fields and
  functions, so it is holomorphic and real at the real parameters (`PairOn.IsFormationFamily.move`).

## References

* Core `prop:deep-membership`, `lem:deep-restriction`, `eq:deep-restriction`,
  `def:evaluation-pairs`, "Continuation along a formation" after `def:derived-terms`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

variable {C : CubeSystem} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier]
  [ConnectedSpace G.carrier] {P : PairSpaceParams N C G} {Ω : ℕ → Finset (Site C.size)}
  {D : ℕ → Set (Finset (Site C.size))} {R : EvaluationRadii} {ρ : EvaluationRoots C G}

/-- **`prop:deep-membership` for families: the restriction of a family of pairs of `𝔈°_m(X̂; ρ̄)`
to a finer scale is a family of pairs of `𝔈°_j(X; θρ̄)`** (Core `prop:deep-membership`: "the
restriction of a family of such pairs is a family of such pairs"), for radii with
`eq:deep-restriction` and a connected group: for a family `φ` of `𝔈°_m(X̂; ρ̄)` along a formation
domain `F`, with the gauge field `U` of its base, and an admissible domain `X ⊆ X̂`, there is a
family of `𝔈°_j(X; ρ̄)` along `F`, with the restricted gauge field, which satisfies the explicit
conditions with the radii `θρ̄` throughout and agrees with the restrictions of `φ` in the first
entry, and in the second entry at the interior bonds of `X`.

By induction on the formation, with the same formations, scales, fields and functions: the roots
and the pairs with a free field restrict to their restrictions, and the moved pairs to the moves of
the restrictions. -/
theorem IsEvaluationFamily.exists_restrict {ι : Type*} [Finite ι] {F : FormationDomain ι}
    (hΩ : Antitone Ω) {j m : ℕ} (hjm : j < m)
    (h₀ : ((C.L : ℝ) ^ (m - j))⁻¹ * R.ρ₀ m ≤ R.θ * R.ρ₀ j)
    (h₁ : ((C.L : ℝ) ^ (m - j))⁻¹ * R.ρ₁ m ≤ R.θ * R.ρ₁ j)
    {X Y : Finset (Site C.size)} (hXY : X ⊆ Y) (hXD : X ∈ D j) {φ : (ι → ℂ) → PairOn N Y}
    {U : SupportField G Y} (h : IsEvaluationFamily P Ω D R ρ F m Y φ U) :
    ∃ φ' : (ι → ℂ) → PairOn N X,
      IsEvaluationFamily P Ω D R ρ F j X φ' (SupportField.restrict X (U.extend 1)) ∧
      (∀ z ∈ F, HasExplicitConditions P Ω (R.scaledBounds P.β j) j (φ' z)
        (SupportField.restrict X (U.extend 1))) ∧
      (∀ z ∈ F, ∀ b, (φ' z).U b = ((φ z).restrict hXY).U b) ∧
      ∀ z ∈ F, ∀ b : bondsIn X, b.1 ∈ innerBondsIn X → (φ' z).J b = ((φ z).restrict hXY).J b := by
  have hXint : IsInteriorDomain C Ω j X := (h.isInteriorDomain.mono hXY).anti hΩ hjm.le
  have hjk : j ≤ C.k := hjm.le.trans h.le_k
  induction h with
  | trivial hYD hY hk =>
    refine ⟨fun _ ↦ PairOn.trivial, ?_, ?_, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩ <;>
      rw [SupportField.restrict_extend_one]
    · exact .trivial hXD hXint hjk
    · exact fun _ _ ↦ ⟨0, 0, isLayerPairRep_trivial_scaledBounds P.β_lt_one.le P.Br_nonneg⟩
  | minimiser hYD hY hk hφ hr hE =>
    have E z (hz : z ∈ F) := (hE z hz).deepRestrict hXY hk hY hΩ hjm h₀ h₁
    exact ⟨_, .minimiser hXD hXint hjk (hφ.restrict hXY)
      (fun z hz ↦ ρ.minimiser_restrict hXY hjm.le (hr z hz))
      (fun z hz ↦ (E z hz).plusBounds_of_scaledBounds), E, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  | chainRoot hYD hY hk hφ hr hE =>
    have E z (hz : z ∈ F) := (hE z hz).deepRestrict hXY hk hY hΩ hjm h₀ h₁
    exact ⟨_, .chainRoot hXD hXint hjk (hφ.restrict hXY)
      (fun z hz ↦ ρ.chainRestrict_restrict hXY hjm.le (hr z hz))
      (fun z hz ↦ (E z hz).plusBounds_of_scaledBounds), E, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  | @move m i Y X' φ' U' φ A ψ hij hYX' hYD hY h' hA hψ hAr hψr hφ hm hE _ =>
    have hik : i ≤ C.k := by have := h'.le_k; omega
    rw [SupportField.restrict_restrict_extend hXY]
    have E z (hz : z ∈ F) := (hE z hz).deepRestrict hXY (hij.trans hik) hY hΩ hjm h₀ h₁
    simp only [SupportField.restrict_restrict_extend hXY] at E
    have H z (hz : z ∈ F) := (hm z hz).restrict_of_subset hXY hYX'
      (h'.hasExplicitConditions hz) hik (E z hz)
    exact ⟨_, .move A ψ (hjm.le.trans hij) (hXY.trans hYX') hXD hXint h' hA hψ hAr hψr
      ((h'.isFormationFamily.restrict (hXY.trans hYX')).move P.setting.hG _ hA hAr hψ hψr)
      (fun z hz ↦ (H z hz).1) (fun z hz ↦ (H z hz).2.1.plusBounds_of_scaledBounds),
      fun z hz ↦ (H z hz).2.1, fun z hz ↦ (H z hz).2.2.1, fun z hz ↦ (H z hz).2.2.2⟩
  | @freeField m i Y X' φ' U' φ A hij hYX' hYD hY h' hr hA hAr hφ hf hE _ =>
    have hik : i ≤ C.k := h'.le_k
    rw [SupportField.restrict_restrict_extend hXY]
    have E z (hz : z ∈ F) := (hE z hz).deepRestrict hXY (hij.trans hik) hY hΩ hjm h₀ h₁
    simp only [SupportField.restrict_restrict_extend hXY] at E
    exact ⟨_, .freeField A (hjm.le.trans hij) (hXY.trans hYX') hXD hXint h' hr hA hAr
      (hφ.restrict hXY) (fun z hz ↦ (hf z hz).restrict_of_subset hXY hYX' hik)
      (fun z hz ↦ (E z hz).plusBounds_of_scaledBounds), E, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  | @gauge m Y φ U h u ih =>
    obtain ⟨φ₀, h₀', E, hU, hJ⟩ := ih hjm h₀ h₁ hXY
    rw [SupportField.restrict_gauge_extend hXY]
    exact ⟨fun z ↦ (φ₀ z).gauge fun x ↦ (u x : GLN), h₀'.gauge u,
      fun z hz ↦ (E z hz).gauge hjk u,
      fun z hz ↦ (PairOn.gauge_agree_restrict hXY (hU z hz) (hJ z hz) _).1,
      fun z hz ↦ (PairOn.gauge_agree_restrict hXY (hU z hz) (hJ z hz) _).2⟩

/-- **`prop:deep-membership` for the sets of the families**: the restriction to an admissible
domain `X ⊆ X̂` of a finer scale `j < m` of a pair of `𝔈°_m(X̂; ρ̄)` agrees with a pair of
`𝔈°_j(X; θρ̄)` in the first entry, and in the second entry at the interior bonds of `X`, for radii
with `eq:deep-restriction` and a connected group. -/
theorem exists_mem_scaledEvaluationFamilyPairs_restrict (hΩ : Antitone Ω) {j m : ℕ} (hjm : j < m)
    (h₀ : ((C.L : ℝ) ^ (m - j))⁻¹ * R.ρ₀ m ≤ R.θ * R.ρ₀ j)
    (h₁ : ((C.L : ℝ) ^ (m - j))⁻¹ * R.ρ₁ m ≤ R.θ * R.ρ₁ j)
    {X Y : Finset (Site C.size)} (hXY : X ⊆ Y) (hXD : X ∈ D j) {q : PairOn N Y}
    (hq : q ∈ evaluationFamilyPairs P Ω D R ρ m Y) :
    ∃ q' ∈ scaledEvaluationFamilyPairs P Ω D R ρ j X, (∀ b, q'.U b = (q.restrict hXY).U b) ∧
      ∀ b : bondsIn X, b.1 ∈ innerBondsIn X → q'.J b = (q.restrict hXY).J b := by
  obtain ⟨ι, hι, F, φ, U, h, z, hz, rfl⟩ := hq
  obtain ⟨φ', h', E, hU, hJ⟩ := h.exists_restrict hΩ hjm h₀ h₁ hXY hXD
  exact ⟨φ' z, ⟨ι, hι, F, φ', _, h', E, z, hz, rfl⟩, hU z hz, hJ z hz⟩

end WilsonLoop

end CoreLean
