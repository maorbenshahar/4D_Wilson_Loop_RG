import CoreLean.WilsonLoop.Proof.HistoryVolume

/-!
# The shared scales of two runs: shifted cube systems and labels which agree on them

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:two-runs`) compares
run A, the construction for the cutoff `K` stopped after `K'` steps, with run B, for `K + 1`,
stopped after `K' + 1` steps.  Their fine lattices differ by one blocking step, and the step `k` of
run A and the step `k + 1` of run B make their choices at the same *shared scale* `k`, with the
same parameters (`lem:shared-parameters`).  Matched terms have the same labels at the shared
scales `j ≥ 1` (Supplement `S-lem:matched-terms`), and the extra step of run B is trivial on them.

This file formalises these relations for the cube systems and the labels of the Core.  With them,
the history of a component of run A is, shifted by one scale, the history of the corresponding
part of the region of run B: a component of run A born at the scale `b` yields a component of run B
born at the latest at `b + 1`, which is what `cor:unmatched-old` needs for the old pairs.

## Main definitions

* `CoreLean.WilsonLoop.blockSite`, `CoreLean.WilsonLoop.blockPreimage`: the blocking of a lattice
  with `s n` sites per side onto that with `n`, by blocks of `s` sites centred at the multiples of
  `s`, and the preimage of a set of sites under it.
* `CoreLean.WilsonLoop.CubeSystem.IsShift C C'`: `C'` is the cube system of run B for the cube
  system `C` of run A: one more step, the same torus, and the same grids at the shared scales
  ([WL] `lem:shared-parameters`(i)).
* `CoreLean.WilsonLoop.Label.AgreeShifted ℓA ℓB`: a label of run A of the order `n` and one of run B
  of the order `n + 1` have the same sets `Ω`, `Λ`, `S` at the shared scales `j ≥ 1` and the same
  relic regions (Supplement `S-lem:matched-terms`).

## Main statements

* `blockSite_surjective`: the blocking is onto; so the preimage of a nonempty set is nonempty
  (`blockPreimage_nonempty`).
* `Label.AgreeShifted.Z_succ`: the regions of large fields of run B at the scale `j + 1` are the
  preimages of those of run A at the scale `j`, for `j ≥ 1`.
* `Label.AgreeShifted.birthScale_blockPreimage`: if the extra step of run B is trivial
  (`Z^B_1 = ∅`), the preimage of a nonempty set is born one scale later, at the same shared scale.
* `Label.exists_mem_largeComponents_of_mem_Z`: the components cover the region of large fields.
* `Label.AgreeShifted.not_isYoung_succ`: a label of run A which is not young at the scale `j` has a
  matched label of run B which is not young at the scale `j + 1`.

## Implementation notes

* The two lattices have the types `Site C.size` and `Site C'.size`, with `C'.size = L · C.size`
  (`CubeSystem.IsShift.size_eq`) but not by definition; the blocking map is defined for any two
  sizes (`blockIdx` is), and its properties use the equation.
* The extra step of run B is not part of `Label.AgreeShifted`: the matched terms are those whose
  extra step is trivial, and [WL] `lem:matched-decomposition` characterises them by the labels
  (`TwoRunTerms.mem_range_matching_iff`).
* The exponent `e_R(0)` of run B, of its extra step, is not determined by run A and is left free.

## References

* [WL] `sec:two-runs`, `lem:shared-parameters`; `sec:matched-decomposition`:
  `lem:matched-decomposition`, `eq:young-old`, `cor:unmatched-old`.
* Supplement `S-def:matched-terms`, `S-lem:matched-terms`.
-/

open Finset

namespace CoreLean

namespace WilsonLoop

/-! ### The blocking of a finer lattice -/

section Blocking

variable {n m : ℕ} [NeZero n]

/-- **The blocking of a lattice by blocks of `s` sites**: the site of the lattice with `m` sites per
side whose block (of the lattice with `n = s m` sites per side, `s` odd, centred at the multiple
`s y`) contains `x`.  It is the index `CubeGrid.cubeOf` of the cells of side `s`. -/
def blockSite (s m : ℕ) (x : Site n) : Site m :=
  fun μ ↦ blockIdx s m (x μ)

/-- The preimage of a set of sites under the blocking. -/
def blockPreimage (s : ℕ) (Y : Finset (Site m)) : Finset (Site n) :=
  univ.filter fun x ↦ blockSite s m x ∈ Y

@[simp]
theorem mem_blockPreimage {s : ℕ} {Y : Finset (Site m)} {x : Site n} :
    x ∈ blockPreimage (n := n) s Y ↔ blockSite s m x ∈ Y := by
  simp [blockPreimage]

theorem blockPreimage_compl [NeZero m] (s : ℕ) (Y : Finset (Site m)) :
    blockPreimage (n := n) s Yᶜ = (blockPreimage s Y)ᶜ := by
  ext x
  simp

/-- The blocking sends the centre `s y` of a block to `y`. -/
theorem blockSite_blockCtr [NeZero m] {s : ℕ} (h : s * m = n) (hs : Odd s) (y : Site m) :
    blockSite s m (fun μ ↦ (blockCtr s (y μ) : ZMod n)) = y :=
  funext fun μ ↦ blockIdx_blockCtr h hs (y μ)

/-- The blocking is onto. -/
theorem blockSite_surjective [NeZero m] {s : ℕ} (h : s * m = n) (hs : Odd s) :
    Function.Surjective (blockSite (n := n) s m) :=
  fun y ↦ ⟨_, blockSite_blockCtr h hs y⟩

/-- The preimage under the blocking of a set is nonempty iff the set is. -/
@[simp]
theorem blockPreimage_nonempty [NeZero m] {s : ℕ} (h : s * m = n) (hs : Odd s)
    {Y : Finset (Site m)} : (blockPreimage (n := n) s Y).Nonempty ↔ Y.Nonempty := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨_, mem_blockPreimage.1 hx⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := blockSite_surjective h hs y
  exact ⟨x, mem_blockPreimage.2 hy⟩

/-- The preimage under the blocking of a set is empty iff the set is. -/
@[simp]
theorem blockPreimage_eq_empty [NeZero m] {s : ℕ} (h : s * m = n) (hs : Odd s)
    {Y : Finset (Site m)} : blockPreimage (n := n) s Y = ∅ ↔ Y = ∅ := by
  simpa only [not_nonempty_iff_eq_empty] using (blockPreimage_nonempty h hs).not

end Blocking

/-! ### Shifted cube systems -/

namespace CubeSystem

/-- **The cube system of run B for that of run A** ([WL] `sec:two-runs`, `lem:shared-parameters`):
`C'` has one more step, the same blocking factor and torus, and the same grids at the shared
scales: `M`, `M₂` and `R_{j+1}` of `C'` are `M`, `M₂` and `R_j` of `C`.  The exponent of `R_0` of
`C'`, that of the extra step, is free. -/
structure IsShift (C C' : CubeSystem) : Prop where
  L_eq : C'.L = C.L
  k_eq : C'.k = C.k + 1
  mT_eq : C'.mT = C.mT
  eM_eq : C'.eM = C.eM
  eM₂_eq : C'.eM₂ = C.eM₂
  eR_succ : ∀ j, C'.eR (j + 1) = C.eR j

variable {C C' : CubeSystem}

/-- The fine lattice of run B has `L` times as many sites per side. -/
theorem IsShift.size_eq (h : C.IsShift C') : C'.size = C.L * C.size := by
  rw [Scales.size, Scales.size, h.L_eq, h.mT_eq, h.k_eq, ← add_assoc, pow_succ]
  ring

end CubeSystem

/-! ### Labels which agree at the shared scales -/

namespace Label

variable {C C' : CubeSystem} {n : ℕ}

/-- **A label of run A and a label of run B agree at the shared scales** (Supplement
`S-lem:matched-terms`: "two matched terms have the same sets `Ω_j`, `Λ_j`, `S_j`, `Z_j` at every
shared scale `j ≥ 1`, the same relic regions"): the sets of `ℓB` at the scale `j + 1` are the
preimages under the blocking of those of `ℓA` at the scale `j`, for `j ≥ 1`, and the relic regions
`(X, m)` of `ℓB` are the regions `(φ⁻¹ X, m + 1)` for those of `ℓA`. -/
structure AgreeShifted (ℓA : Label C n) (ℓB : Label C' (n + 1)) : Prop where
  Ω_succ : ∀ j, 1 ≤ j → ℓB.Ω (j + 1) = blockPreimage C.L (ℓA.Ω j)
  Λ_succ : ∀ j, 1 ≤ j → ℓB.Λ (j + 1) = blockPreimage C.L (ℓA.Λ j)
  S_succ : ∀ j, 1 ≤ j → ℓB.S (j + 1) = blockPreimage C.L (ℓA.S j)
  relics_eq : ℓB.relics = ℓA.relics.image fun p ↦ (p.1 + 1, blockPreimage C.L p.2)

variable {ℓA : Label C n} {ℓB : Label C' (n + 1)}

/-- **The regions of large fields at the shared scales**: `Z^B_{j+1} = φ⁻¹ Z^A_j` for `j ≥ 1`. -/
theorem AgreeShifted.Z_succ (h : ℓA.AgreeShifted ℓB) {j : ℕ} (hj : 1 ≤ j) :
    ℓB.Z (j + 1) = blockPreimage C.L (ℓA.Z j) := by
  rw [Z, Z, h.Λ_succ j hj, blockPreimage_compl]

/-- A site of run B lies in the region of large fields at the shared scale `j ≥ 1` iff its block
does. -/
theorem AgreeShifted.mem_Z_succ_iff (h : ℓA.AgreeShifted ℓB) {j : ℕ} (hj : 1 ≤ j)
    {x : Site C'.size} : x ∈ ℓB.Z (j + 1) ↔ blockSite C.L C.size x ∈ ℓA.Z j := by
  rw [h.Z_succ hj, mem_blockPreimage]

/-- At a shared scale `j ≥ 1`, run B has no large field iff run A has none. -/
theorem AgreeShifted.Z_succ_eq_empty_iff (h : ℓA.AgreeShifted ℓB) (hC : C.IsShift C') {j : ℕ}
    (hj : 1 ≤ j) : ℓB.Z (j + 1) = ∅ ↔ ℓA.Z j = ∅ := by
  rw [h.Z_succ hj, blockPreimage_eq_empty hC.size_eq.symm C.odd_L]

/-- **The birth scale at the shared scales** (Supplement `S-def:matched-terms`(iii)): if the
extra step of run B is trivial, `Z^B_1 = ∅`, the preimage under the blocking of a nonempty set of
sites of run A is born one scale later in run B, at the same shared scale. -/
theorem AgreeShifted.birthScale_blockPreimage (h : ℓA.AgreeShifted ℓB) (hC : C.IsShift C')
    (h1 : ℓB.Z 1 = ∅) {X : Finset (Site C.size)} (hX : X.Nonempty) :
    ℓB.birthScale (blockPreimage C.L X) = ℓA.birthScale X + 1 := by
  have hsurj := blockSite_surjective (n := C'.size) hC.size_eq.symm C.odd_L
  -- at the scales `j + 1 ≥ 2` the preimage meets `Z^B_{j+1}` iff `X` meets `Z^A_j`
  have key : ∀ j, 1 ≤ j →
      ((ℓB.Z (j + 1) ∩ blockPreimage C.L X).Nonempty ↔ (ℓA.Z j ∩ X).Nonempty) := fun j hj ↦ by
    rw [h.Z_succ hj]
    constructor
    · rintro ⟨x, hx⟩
      simp only [mem_inter, mem_blockPreimage] at hx
      exact ⟨_, mem_inter.2 hx⟩
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨x, by simpa using hy⟩
  have hXB : (blockPreimage (n := C'.size) C.L X).Nonempty :=
    (blockPreimage_nonempty hC.size_eq.symm C.odd_L).2 hX
  have hbA := one_le_birthScale (ℓ := ℓA) hX
  refine le_antisymm (birthScale_le ((key _ hbA).2 (nonempty_inter_Z_birthScale hX))) ?_
  -- the preimage does not meet `Z^B_0 = ∅` nor `Z^B_1 = ∅`
  obtain ⟨j, hj⟩ : ∃ j, ℓB.birthScale (blockPreimage C.L X) = j + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 (one_le_birthScale hXB))
  have hne := nonempty_inter_Z_birthScale (ℓ := ℓB) hXB
  rw [hj] at hne ⊢
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · rw [h1, empty_inter] at hne
    exact absurd hne not_nonempty_empty
  · exact Nat.succ_le_succ (birthScale_le ((key j hj1).1 hne))

end Label

/-! ### Components and young labels at the shared scales -/

namespace Label

variable {C : CubeSystem} {ord : ℕ}

/-- **The components cover the region of large fields**: every site of `Z_ord` lies in a component
of `Z_ord`. -/
theorem exists_mem_largeComponents_of_mem_Z (ℓ : Label C ord) {x : Site C.size}
    (hx : x ∈ ℓ.Z ord) :
    ∃ Y ∈ ℓ.largeComponents, x ∈ (C.pi ord ℓ.ord_le).unionSites Y := by
  set c := (C.pi ord ℓ.ord_le).cubeOf x
  have hc : c ∈ ℓ.largeCubes ord ℓ.ord_le :=
    CubeGrid.mem_inner.2 ((ℓ.isUnion_Z le_rfl) x hx)
  exact ⟨_, Cubes.mem_components.2 ⟨c, hc, rfl⟩,
    CubeGrid.mem_unionSites.2 (Cubes.self_mem_component hc)⟩

/-- A site of the region of large fields at a scale `b ≤ ord` lies in a component of `Z_ord` born
at the latest at `b`. -/
theorem exists_mem_largeComponents_birthScale_le (ℓ : Label C ord) {b : ℕ} (hb : b ≤ ord)
    {x : Site C.size} (hx : x ∈ ℓ.Z b) :
    ∃ Y ∈ ℓ.largeComponents, ℓ.birthScale ((C.pi ord ℓ.ord_le).unionSites Y) ≤ b := by
  obtain ⟨Y, hY, hxY⟩ := ℓ.exists_mem_largeComponents_of_mem_Z (ℓ.Z_mono hb hx)
  exact ⟨Y, hY, birthScale_le ⟨x, mem_inter.2 ⟨hx, hxY⟩⟩⟩

variable {C' : CubeSystem} {ℓA : Label C ord} {ℓB : Label C' (ord + 1)}

/-- **An old label of run A has an old matched label of run B** ([WL] `eq:young-old`, with
Supplement `S-lem:matched-terms`): if `ℓA` is not young at the scale `j`, then `ℓB` is not young at
the scale `j + 1`, the same shared scale.  A component of `ℓA` born at `b < j` meets `Z^A_b`, and
a site of run B above a point of it lies in `Z^B_{b+1}`, hence in a component of `ℓB` born at the
latest at `b + 1`. -/
theorem AgreeShifted.not_isYoung_succ (h : ℓA.AgreeShifted ℓB) (hC : C.IsShift C') {j : ℕ}
    (hA : ¬ ℓA.IsYoung j) : ¬ ℓB.IsYoung (j + 1) := by
  simp only [IsYoung, not_forall, not_le, exists_prop] at hA ⊢
  obtain ⟨Y, hY, hb⟩ := hA
  have hne := CubeGrid.unionSites_nonempty.2 (nonempty_of_mem_largeComponents hY)
  set b := ℓA.birthScale ((C.pi ord ℓA.ord_le).unionSites Y)
  obtain ⟨y, hy⟩ := nonempty_inter_Z_birthScale (ℓ := ℓA) hne
  obtain ⟨x, hxy⟩ := blockSite_surjective (n := C'.size) hC.size_eq.symm C.odd_L y
  have hb1 : 1 ≤ b := one_le_birthScale hne
  have hbo : b ≤ ord := by
    obtain ⟨z, hz⟩ := hne
    exact birthScale_le ⟨z, mem_inter.2 ⟨unionSites_subset_Z_of_mem_largeComponents hY hz, hz⟩⟩
  have hx : x ∈ ℓB.Z (b + 1) := (h.mem_Z_succ_iff hb1).2 (hxy ▸ (mem_inter.1 hy).1)
  obtain ⟨Y', hY', hb'⟩ := ℓB.exists_mem_largeComponents_birthScale_le (by omega) hx
  exact ⟨Y', hY', by omega⟩

end Label

end WilsonLoop

end CoreLean
