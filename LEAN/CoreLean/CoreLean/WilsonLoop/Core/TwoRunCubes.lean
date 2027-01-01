module

public import CoreLean.WilsonLoop.Core.TwoRunFields

/-!
# The cubes of the walks of two runs

The cubes `□ ∈ 𝒟` of the scale `j` of run A are cubes of the scale `j + 1` of run B, when the
additional domain of run B is the torus.  So the set `Z(σ)` formed with the cubes of run A lies in
that formed with the cubes of run B.

## Main statements

* `exists_isSameCube`: each cube of `𝒟` of run A is a cube of `𝒟` of run B.
* `IsSameCube.enl_subset_ySigma`: the condition `□̃^r ⊆ Y(σ)` passes from run A to run B.
* `TwoRunStep.zA_subset_zB`: `Z^A(σ) ⊆ Z^B(σ)`.

## References

* Supplement `sec:two-run-families`, `def:two-run-step`, `lem:two-run-parameter-operators`.
* Core `def:walk-cubes`(i), `def:parameter-operators`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal WalkFamilies

section Cubes

variable {A : SeqDom} {sh : A.IsLocalShift} {hM : 12 ≤ A.L ^ A.mM} {hR : 12 * A.L ≤ A.R}
  {hM' : 12 ≤ sh.fine.L ^ sh.fine.mM} {hR' : 12 * sh.fine.L ≤ sh.fine.R}
  {ΩA : Set (Tor (ellT A.L A.mT))} {ΩB : Set (Tor (ellT sh.fine.L sh.fine.mT))}

/-- **The cubes of run A are cubes of run B** (Supplement `sec:two-run-families`): if the additional
domain of run B is the torus, each cube of `𝒟` of the scale `j` of run A is a cube of `𝒟` of the
scale `j + 1` of run B.  The Dirichlet domains restrict the cubes of the scale zero only. -/
theorem exists_isSameCube (hD : GridDirichlet A hM hR ΩA) (hD' : GridDirichlet sh.fine hM' hR' ΩB)
    (hE : sh.E = Set.univ) {q : Cube A hM hR} (hq : (toDomainsDirichlet A hM hR hD).InD q) :
    ∃ q' : Cube sh.fine hM' hR', (toDomainsDirichlet sh.fine hM' hR' hD').InD q' ∧
      IsSameCube sh q q' := by
  obtain ⟨⟨i, hi⟩, c⟩ := q
  have hP : (toScales A hM hR).P i = (toScales sh.fine hM' hR').P (i + 1) := by
    change 2 * A.L ^ (A.mT - A.mM + (A.k - i)) = 2 * A.L ^ (A.mT - A.mM + (A.k + 1 - (i + 1)))
    rw [Nat.add_sub_add_right]
  have hs : (toScales sh.fine hM' hR').s (i + 1) = (toScales A hM hR).s i :=
    congrArg (((A.L ^ A.mM : ℕ) : ℝ) * ·) (A.sp_shift i)
  obtain ⟨c', hc'⟩ : ∃ c' : Fin 4 → ZMod ((toScales sh.fine hM' hR').P (i + 1)),
      ∀ μ, (c' μ).val = (c μ).val := by
    rw [← hP]; exact ⟨c, fun _ ↦ rfl⟩
  have hcen : PartitionUnity.cen ((toScales sh.fine hM' hR').s (i + 1)) c' =
      PartitionUnity.cen ((toScales A hM hR).s i) c := by
    funext μ
    simp only [PartitionUnity.cen, PartitionUnity.corner, hc', hs]
  have hΩ (j : ℕ) : sh.fine.Ω (j + 1) = A.Ω j := by
    rcases j.eq_zero_or_pos with rfl | hj
    · rw [sh.fine_Ω_one, hE, A.Ω_zero]
    · exact sh.fine_Ω_succ hj
  refine ⟨⟨⟨i + 1, Nat.succ_lt_succ hi⟩, c'⟩, ?_, rfl, congrArg (qT (ellT A.L A.mT)) hcen⟩
  obtain ⟨ε, h₁, h₂, -⟩ := hq
  have hg : PartitionUnity.gcube (toScales sh.fine hM' hR') (i + 1)
      (PartitionUnity.gc (toScales sh.fine hM' hR') ⟨i + 1, Nat.succ_lt_succ hi⟩ c' ε) =
      PartitionUnity.gcube (toScales A hM hR) i
        (PartitionUnity.gc (toScales A hM hR) ⟨i, hi⟩ c ε) := by
    have hgc : PartitionUnity.gc (toScales sh.fine hM' hR') ⟨i + 1, Nat.succ_lt_succ hi⟩ c' ε =
        PartitionUnity.gc (toScales A hM hR) ⟨i, hi⟩ c ε := by
      funext μ
      have h := congrFun hcen μ
      simp only [PartitionUnity.gc, hs] at h ⊢
      exact congrArg (· + _) h
    rw [hgc]
    simp only [PartitionUnity.gcube, hs]
    rfl
  refine ⟨ε, ?_, ?_, fun h ↦ absurd h (Nat.succ_ne_zero i)⟩
  · refine (hg.trans_subset h₁).trans_eq ?_
    exact congrArg (qT (ellT A.L A.mT) ⁻¹' ·) (hΩ i).symm
  · intro h
    refine h₂ ((hg.symm.trans_subset h).trans_eq ?_)
    exact congrArg (qT (ellT A.L A.mT) ⁻¹' ·) (hΩ (i + 1))

/-- **The enlargement of the same cube lies in `Y(σ)` for both runs**: `Y(σ)` is a union of cubes of
`π_n` (Core `def:parameter-operators`(i)), and a cube of `π_n` meets `□̃^r` in the sites of run B
only if it does in those of run A. -/
theorem IsSameCube.enl_subset_ySigma {q : Cube A hM hR} {q' : Cube sh.fine hM' hR'}
    (h : IsSameCube sh q q') {r m n : ℕ} (hmn : m + n ≤ A.mT + A.k)
    {Yc : Set (Tor (ellT A.L A.mT))} {σ : Finset (Tor (ellT A.L A.mT))}
    (hc : IsCellUnion A m n Yc) (hσ : (σ : Set _) ⊆ paramCubes (S := A) m n Yc)
    (hq : enl q r ⊆ YSigma (S := A) m n Yc σ) :
    enl q' r ⊆ YSigma (S := sh.fine) m (n + 1) Yc σ := by
  intro y hy
  rw [ParameterFamilies.ySigma_eq, region_fine_succ]
  obtain ⟨c, hcL, hyc⟩ := cells_cover (piSide_pos (S := A) m n) (sh.fine.ef y)
  obtain ⟨x, hx, hxc⟩ := (h.exists_mem_cell_iff r hcL).1 ⟨y, hy, hyc⟩
  obtain ⟨C, hC, rfl⟩ := hc
  rcases hq hx with hx' | hx'
  · obtain ⟨c', hc', hxc'⟩ := Set.mem_iUnion₂.1 hx'
    obtain rfl := cell_unique hmn hcL (hC hc') hxc hxc'
    exact Or.inl (Set.mem_biUnion hc' hyc)
  · obtain ⟨c', hc', hxc'⟩ := Set.mem_iUnion₂.1 hx'
    obtain rfl := cell_unique hmn hcL (hσ hc').1 hxc hxc'
    exact Or.inr (Set.mem_biUnion hc' hyc)

end Cubes

namespace TwoRunStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}
  {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))} {σ : Finset (Tor (ellT T.A.L T.A.mT))}
  {s : Tor (ellT T.A.L T.A.mT) → ℂ}

/-- **`Z^A(σ) ⊆ Z^B(σ)`**: the set `Z(σ)` formed with the cubes and the sites of run A lies in that
of run B (Supplement `def:two-run-step`; Core `def:parameter-operators`). -/
theorem zA_subset_zB (hs : T.IsParameter Yc σ s) : T.zA Yc σ ⊆ T.zB Yc σ := by
  rintro _ ⟨q, hq, hY, x, hx, rfl⟩
  obtain ⟨q', hq', h⟩ := exists_isSameCube T.famA.hD T.famB.hD T.E_eq hq
  obtain ⟨z, hz⟩ := T.shift.exists_fine_ef_eq x
  exact ⟨q', hq', h.enl_subset_ySigma T.famA.le_top hs.centre hs.cells hY, z,
    (h.mem_enl_iff 4 z).2 (hz ▸ hx), hz⟩

end TwoRunStep

end CoreLean.WilsonLoop
