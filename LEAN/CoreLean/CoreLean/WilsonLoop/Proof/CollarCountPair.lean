module

public import CoreLean.WilsonLoop.Proof.CollarGroups
public import CoreLean.WilsonLoop.Proof.CountWeightTotals

/-!
# The counts at a new region for two tori

[WL] `prop:torus-consistency`(iii) applies the counts of `prop:collar-count` and
`prop:collar-groups` to the pairs which the groups on one torus form with their partners on a
larger one. The counts are inequalities between nonnegative numbers, so they are stated here for
arbitrary weights of the members and occurrences and arbitrary sizes of the groups.

## Main statements

* `DressedLoopForm.CountWeights.exists_vertexTotals_collar`: the rooted totals with the two
  amplitudes `α`, `α'` of `eq:collar-total`, for arbitrary count weights.
* `StepGroup.tsum_isAtCollar_le_of_vertexTotals`: the sum over the groups at the collar, with the
  decay of `eq:collar-bound`, for arbitrary activities with such totals.

## Implementation notes

An activity with the amplitude `α` or `α'` is at most the one with the amplitude `α + α'`, and the
totals are linear in the amplitude. So the count with one amplitude
(`CountWeights.exists_vertexTotals`) applies, with `ρ = 1`: the coupling enters that count only
through products, and no positivity of `ρ` is needed.

For one dressed loop the weights are those of `IsDressed.countWeights`, and
`IsDressed.exists_rootedTotals_collar` is that case. For pairs they are those of
`countWeights_pairNorm`. By `eq:vacuum-factor-pair` the cost `u` of a polymer is then `2c` instead
of `c`, which `Cubes.collar_cost_two_mul_le_one` allows.

The groups are those of `StepGroup`; exterior tensors are not covered.

## References

[WL] `eq:collar-total`, `prop:collar-count`, `prop:collar-groups`(iii), `eq:collar-bound`,
`prop:torus-consistency`(iii), `eq:vacuum-factor-pair`, `lem:pair-norm`.
-/

public section

open Finset
open scoped ENNReal

namespace CoreLean.WilsonLoop

/-- The total of the members and occurrences depends on the production constant and `ρ` only
through their product. -/
theorem oldRootedTotal_mul_one (K S E ρ : ℝ) :
    oldRootedTotal K (S * ρ) E 1 = oldRootedTotal K S E ρ := by
  unfold oldRootedTotal
  ring

namespace MarkedConstituent

variable {n : ℕ} {π π' : CubeGrid n} {ι : Type*}

/-- The bound of a marked activity with the two amplitudes `α`, `α'` of [WL] `eq:collar-total` is
at most the bound with the one amplitude `α + α'`. -/
theorem ofReal_collarAmplitude_mul_le (v : MarkedConstituent π π' ι) (𝒩 : Finset π'.Idx)
    [Decidable (v.touched = ∅)] [Decidable (Disjoint v.polymer 𝒩)]
    (y : ι → ℝ≥0∞) {α α' : ℝ} (ϖ s s' : ℝ) (hα : 0 ≤ α) (hα' : 0 ≤ α') :
    ENNReal.ofReal ((if v.touched = ∅ then if Disjoint v.polymer 𝒩 then α else α' else ϖ) *
        Real.exp s * Real.exp s' * ∏ W ∈ v.touched, (y W).toReal) ≤
      ENNReal.ofReal ((if v.touched = ∅ then α + α' else ϖ) *
        Real.exp s * Real.exp s' * ∏ W ∈ v.touched, (y W).toReal) := by
  have : 0 ≤ ∏ W ∈ v.touched, (y W).toReal := prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  gcongr
  split_ifs <;> linarith

end MarkedConstituent

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] [Fintype κ]
  {γ : κ → List (Bond C.size)} {k : ℕ} {hk : k + 1 ≤ C.k}
  {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk).Idx)}
  {Λ : ℝ} {π : ∀ i, UnitaryRep G (d i)} {c : DressedLoopConstants Λ}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}

open Classical in
/-- **The rooted totals at a new region for arbitrary count weights** ([WL] `eq:collar-total`, in
the proof of `prop:collar-count`, as used for pairs in `prop:torus-consistency`(iii)). The polymer
vertices without members have the amplitude `α` if their polymer is disjoint from `𝒩` and `α'`
otherwise, those with members have `ϖ`. Their totals are `2Jα`, `2Jα'` and `3JKϖE`; the members and
occurrences have `E_o`. Only occurring vertices are counted.

The bound `hR` of the marked factors, before the cluster charges, is assumed here (for pairs
expected from `prop:marked-size` and `prop:collar-size` with `lem:pair-norm`, and
`eq:vacuum-factor-pair`), as is the cluster bound `hB` (expected from Core
`lem:fluctuation-kp`(iv)). -/
theorem DressedLoopForm.CountWeights.exists_vertexTotals_collar
    {y : TermGroup C γ t.label.ord_le → ℝ≥0∞} {z : Multiset (TermGroup C γ t.label.ord_le) → ℝ}
    {w : TermGroup C γ t.label.ord_le → ℝ} {E Q : ℝ} (hW : F.CountWeights c y z w E Q)
    (B : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℝ)
    (R : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le) → ℝ≥0∞)
    (𝒩 : Finset (C.pi (k + 1) hk).Idx) (r r₁ u α α' ϖ ρ S K J : ℝ)
    (h : F.IsDressed π c b a hG) (hZ : t.label.NoLargeFields)
    (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M)) (hΛ : 2 ≤ Λ)
    (hc : CountConditions c.ν Λ C.L r r₁)
    (hu : (6 * Real.exp 1 + 1) * u + 1 / 800 ≤ 1)
    (hB : ∀ M, Cubes.WeightedClusterBound M B (u * #M))
    (hα : 0 ≤ α) (hα' : 0 ≤ α') (hϖ : 0 ≤ ϖ) (hE : 0 ≤ E)
    (hK : K = boxCount c.ν Λ (unitConstant Λ) C.L C.M)
    (hJ : J = polymerRootCount (polymerRootRate c.ν Λ (unitConstant Λ) C.L) *
      ((C.L : ℝ) ^ 4 * Real.exp (-componentRate C.L r r₁)))
    (hsmall : Real.exp (1 / 50) * K * E ≤ 1 / 2)
    (hQ : 0 ≤ Q) (hQS : Q ≤ 2 * S * ρ)
    (hocc : 10368 * unitConstant Λ * Real.exp (1 / 60) * S * ρ ≤ c.ν)
    (hR : ∀ v, .inr v ∈ StepGroup.occurringVertices hk F P → R v ≤
      ENNReal.ofReal ((if v.touched = ∅ then if Disjoint v.polymer 𝒩 then α else α' else ϖ) *
        Real.exp (-(markedPolymerRate r - u) * #v.polymer) *
        Real.exp (-componentRate C.L r r₁ * #(v.components.sup id)) *
        ∏ W ∈ v.touched, (y W).toReal)) :
    ∃ q, StepGroup.VertexTotals hk F P c
      (StepGroup.constituentActivity y z fun M ↦
        R M * ∏ Γ ∈ M.clusters, StepGroup.clusterCharge B Γ)
      q (2 * J * α + 2 * J * α' + 3 * J * K * ϖ * E) (oldRootedTotal K S E ρ) := by
  have hcount := hW.exists_vertexTotals P B R r r₁ u ϖ 1 (S * ρ) (α + α') K J
    (2 * J * (α + α')) (3 * J * K) h hZ hP hγ hΛ hc hu hB hϖ hE zero_le_one (add_nonneg hα hα')
    hK hJ le_rfl le_rfl hsmall hQ (by linarith) (by linarith) fun v hv ↦ by
      rw [mul_one]
      exact (hR v hv).trans (v.ofReal_collarAmplitude_mul_le 𝒩 y ϖ _ _ hα hα')
  rwa [oldRootedTotal_mul_one, mul_one, mul_add] at hcount

/-- **The groups at the collar for arbitrary activities** ([WL] `prop:collar-groups`(iii),
`eq:collar-bound`, as used for pairs in `prop:torus-consistency`(iii)). The groups at the collar of
`Λ'` made at the traversal `n` are summed with the constant `2 e^{2ν} T / ν`, where `T` is the
bracket of `eq:collar-count` in the given totals, and with the decay in the distance of `n` to the
collar. With `CountWeights.exists_vertexTotals_collar`, `Eα = 2Jα + 2Jα'` and `Eβ = 3JKϖE`.

The sizes `S` are arbitrary. For pairs take the pair norm `𝒩(Y_𝒢, Ỹ_𝒢)`: nothing is subtracted at
the collar, and the bound `hS` by the group product is assumed here (expected from `eq:group-sup`
with `lem:pair-norm`(ii)). Also assumed here are the rooted totals `hR` (expected from
`prop:rooted-sums` and `eq:collar-total`), their smallness `hE` (a hypothesis of
`prop:collar-count`) and the sums `hp` of the products over the groups with one vertex set
(expected from `lem:group-weight`). -/
theorem StepGroup.tsum_isAtCollar_le_of_vertexTotals {r : ℕ}
    (hF : F.IsDressed π c b a hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ r) {τ : ℝ} (hΛ : 2 ≤ Λ) (hτ : τ ≤ c.ν / C.M)
    {act : TermConstituent γ t.label.ord_le hk → ℝ≥0∞}
    {w : TermConstituent γ t.label.ord_le hk → ℝ} {Eα Eβ Eo : ℝ}
    (hR : VertexTotals hk F P c act w (Eα + Eβ) Eo) (hα : 0 ≤ Eα) (hβ : 0 ≤ Eβ)
    (hE : Eα + Eβ + Eo ≤ c.ν / 2) {p : StepGroup hk F P → ℝ≥0∞}
    (hp : ∀ A : StepGroup hk F P,
      ∑' g : {g : StepGroup hk F P // g.vertexSet = A.vertexSet}, p g ≤ ∏ v ∈ A.vertexSet, act v)
    (Λ' : Finset (Site C.size)) (q : ℕ) {S : StepGroup hk F P → ℝ≥0∞}
    (hS : ∀ A Δ, A.IsMadeAt (.inr Δ) → A.IsAtCollar Λ' q → S A ≤ A.groupProduct τ (p A))
    (n : κ × ℕ) {θ : StepGroup hk F P → ℝ}
    (hθ : ∀ A, A.IsMadeAt (.inl n) → θ A ≤ c.ν * A.toInsertionGroup.size C.M / 16) :
    ∑' A : StepGroup hk F P, {A | A.IsMadeAt (.inl n) ∧ A.IsAtCollar Λ' q}.indicator
      (fun A ↦ A.weightedSize (θ A) c.ν (3 / 4 * extentRate c.ν Λ) (S A)) A ≤
        ENNReal.ofReal (2 * Real.exp (2 * c.ν) / c.ν * sizeBoundTotal c.ν Eα Eβ Eo) *
          ENNReal.ofReal (attachmentDecay γ (C.L ^ (k + 1)) C.M (extentRate c.ν Λ) n
            ((C.pi (k + 1) hk).unionSites (collarCubes (C.pi (k + 1) hk) Λ'ᶜ (2 * q)))) := by
  obtain ⟨B, -, hprod, hsize⟩ :=
    exists_sizeBound_of_vertexTotals hF hP hγ hΛ hτ hR hα hβ hE hp
  obtain ⟨u, -, hu⟩ := exists_cubes_of_isMadeAt (F := F) (P := P) hγ (.inl n)
  refine tsum_isAtCollar_le hγ hsize c.ν_pos.le c.extentRate_pos.le n Λ' q hθ fun A hA hcoll ↦ ?_
  obtain ⟨Δ, -, hΔ⟩ := hu A hA
  rw [hprod A Δ hΔ]
  exact hS A Δ hΔ hcoll

end CoreLean.WilsonLoop
