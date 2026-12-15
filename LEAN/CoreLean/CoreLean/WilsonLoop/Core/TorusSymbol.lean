import CoreLean.WilsonLoop.Core.TorusStep

/-!
# Symbols on the momenta of functions on the tori

Supplement `S-sec:symbols`, "Symbols": the one-loop integrands of the quantities of that section
are given on each torus `(ℤ/K)^d`, as functions `g_K(q', q)` of the labels of the internal and
external momenta, and the source reads them as one function `𝓜(p', p)` of the momenta,
independent of `K` ("whose symbols do not depend on `K`"), to which `S-lem:infinite-volume`
applies.  This file names that reading: `M` is a symbol of the family `g` when it is periodic
modulo `2π ℤ^d` in both momenta, continuous off the singular points `p ≡ 0` and `p' ≡ -kp`,
`k ∈ S`, and equal to `g_K(q', q)` at the momenta `(p_{q'}, p_q)` of the labels, `q ≠ 0` and
`q' ∉ ℤq`, of the tori of large side (`IsTorusSymbolOf`).

Informally, the momenta of the labels of the tori are dense, so the periodicity and the continuity
determine `M` off the singular points from these values, and the properties of `M` used by
`S-lem:infinite-volume` (`IsInfiniteVolumeIntegrand`) are properties of the family `g`.  This
uniqueness is not formalised: it needs the density of the pairs `(p_{q'}, p_q)`, `q ≠ 0`,
`q' ∉ ℤq`, on the tori of large side, and nothing here depends on it.

## Main definitions

* `IsTorusSymbolOf S g M`: `M` is a symbol of the family `g` of functions on the labels of the
  tori, with singular points `p' ≡ -kp`, `k ∈ S`.

## Main statements

* `IsTorusSymbolOf.map`, `IsTorusSymbolOf.map₂`, `IsTorusSymbolOf.add`, `IsTorusSymbolOf.sum`,
  `IsTorusSymbolOf.pi`, …: symbols are stable under continuous operations.
* `IsTorusSymbolOf.map₂_shift`: symbols compose along a shift `p' ↦ p' + kp` of the internal
  momentum, the singular points of the second moving by `-k`.

The sums over the fibres of a family with a symbol are the means of the symbol over the momenta
of the tori: `IsTorusSymbolOf.eventually_torusMean_eq` (`Core/BlochFibreIntegrand.lean`).

## References

* Supplement `S-sec:symbols` ("Symbols"), `S-lem:infinite-volume`.
-/

open Filter Function
open scoped Real

namespace CoreLean.WilsonLoop

variable {ι : Type*} [Fintype ι] {E : Type*} [TopologicalSpace E]

/-- **`M` is a symbol of the family `g` of functions on the labels of the tori** (Supplement
`S-sec:symbols`, "Symbols": the integrand `𝓜(p', p)` of a quantity given on each torus, "whose
symbols do not depend on `K`"): `M(p', p)` is periodic modulo `2π ℤ^ι` in the internal momentum
`p'` and in the external momentum `p`, continuous where `p ≢ 0` and `p' ≢ -kp` for `k ∈ S`
modulo `2π`, and on the tori `(ℤ/K)^ι` of large side it is `g_K(q', q)` at the momenta
`(p_{q'}, p_q)` (`torusMomentum`) of the labels `q ≠ 0` and `q' ∉ ℤq`.

The regular set is that of `IsInfiniteVolumeIntegrand S`. -/
structure IsTorusSymbolOf (S : Finset ℤ) (g : ∀ K : ℕ+, (ι → ZMod K) → (ι → ZMod K) → E)
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E) : Prop where
  /-- `M` is periodic modulo `2π ℤ^ι` in the internal momentum. -/
  periodic_left : ∀ ℓ ∈ EuclideanSpace.cubicLattice ι π, ∀ p' p, M (p' + ℓ) p = M p' p
  /-- `M` is periodic modulo `2π ℤ^ι` in the external momentum. -/
  periodic_right : ∀ ℓ ∈ EuclideanSpace.cubicLattice ι π, ∀ p' p, M p' (p + ℓ) = M p' p
  /-- `M` is jointly continuous where `p ≢ 0` and `p' ≢ -kp` for `k ∈ S`, modulo `2π`. -/
  continuousOn : ContinuousOn (uncurry M)
    {x | 0 < momentumDist x.2 ∧ ∀ k ∈ S, 0 < momentumDist (x.1 + k • x.2)}
  /-- On the tori of large side, `M` is `g` at the momenta of the labels `q ≠ 0`, `q' ∉ ℤq`. -/
  eventually_apply_torusMomentum : ∀ᶠ K : ℕ+ in atTop, ∀ q : ι → ZMod K, q ≠ 0 →
    ∀ q' ∉ AddSubgroup.zmultiples q, M (torusMomentum q') (torusMomentum q) = g K q' q

namespace IsTorusSymbolOf

variable {S S' : Finset ℤ} {F G : Type*} [TopologicalSpace F] [TopologicalSpace G]
  {g : ∀ K : ℕ+, (ι → ZMod K) → (ι → ZMod K) → E} {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
  {g' : ∀ K : ℕ+, (ι → ZMod K) → (ι → ZMod K) → F}
  {M' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F}

/-- **A symbol is a symbol with more singular points.** -/
theorem mono (h : IsTorusSymbolOf S g M) (hS : S ⊆ S') : IsTorusSymbolOf S' g M where
  periodic_left := h.periodic_left
  periodic_right := h.periodic_right
  continuousOn := h.continuousOn.mono fun _ hx ↦ ⟨hx.1, fun k hk ↦ hx.2 k (hS hk)⟩
  eventually_apply_torusMomentum := h.eventually_apply_torusMomentum

/-- **A symbol of a family is a symbol of every family with the same values.** -/
theorem congr (h : IsTorusSymbolOf S g M) {g₁ : ∀ K : ℕ+, (ι → ZMod K) → (ι → ZMod K) → E}
    (hg : ∀ K q' q, g K q' q = g₁ K q' q) {M₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
    (hM : ∀ p' p, M p' p = M₁ p' p) : IsTorusSymbolOf S g₁ M₁ := by
  obtain rfl : g = g₁ := funext fun K ↦ funext fun q' ↦ funext (hg K q')
  obtain rfl : M = M₁ := funext fun p' ↦ funext (hM p')
  exact h

/-- **A constant is a symbol of the constant family.** -/
theorem const (S : Finset ℤ) (x : E) :
    IsTorusSymbolOf S (fun _ _ _ ↦ x) fun (_ _ : EuclideanSpace ℝ ι) ↦ x where
  periodic_left _ _ _ _ := rfl
  periodic_right _ _ _ _ := rfl
  continuousOn := continuousOn_const
  eventually_apply_torusMomentum := .of_forall fun _ _ _ _ _ ↦ rfl

/-- **The image of a symbol under a continuous map is a symbol of the image.** -/
theorem map (h : IsTorusSymbolOf S g M) {φ : E → F} (hφ : Continuous φ) :
    IsTorusSymbolOf S (fun K q' q ↦ φ (g K q' q)) fun p' p ↦ φ (M p' p) where
  periodic_left ℓ hℓ p' p := by rw [h.periodic_left ℓ hℓ]
  periodic_right ℓ hℓ p' p := by rw [h.periodic_right ℓ hℓ]
  continuousOn := hφ.comp_continuousOn h.continuousOn
  eventually_apply_torusMomentum := by
    filter_upwards [h.eventually_apply_torusMomentum] with K hK q hq q' hq'
    rw [hK q hq q' hq']

/-- **The image of two symbols under a continuous map of two variables is a symbol.** -/
theorem map₂ (h : IsTorusSymbolOf S g M) (h' : IsTorusSymbolOf S g' M') {φ : E → F → G}
    (hφ : Continuous (uncurry φ)) :
    IsTorusSymbolOf S (fun K q' q ↦ φ (g K q' q) (g' K q' q)) fun p' p ↦ φ (M p' p) (M' p' p) where
  periodic_left ℓ hℓ p' p := by rw [h.periodic_left ℓ hℓ, h'.periodic_left ℓ hℓ]
  periodic_right ℓ hℓ p' p := by rw [h.periodic_right ℓ hℓ, h'.periodic_right ℓ hℓ]
  continuousOn := hφ.comp_continuousOn (h.continuousOn.prodMk h'.continuousOn)
  eventually_apply_torusMomentum := by
    filter_upwards [h.eventually_apply_torusMomentum, h'.eventually_apply_torusMomentum]
      with K hK hK' q hq q' hq'
    rw [hK q hq q' hq', hK' q hq q' hq']

/-- **Symbols compose along a shift of the internal momentum** (Supplement `S-sec:symbols`,
"Symbols": the internal lines of the one-loop integrand are at the quasi-momenta `p'` and
`p' + p`).  If `M` is a symbol of `g` and `M'` one of `g'`, then `φ(M'(p' + kp, p), M(p', p))` is
a symbol of `φ(g'_K(q' + kq, q), g_K(q', q))`, singular where `M` is and where `M'` is at the
shifted momentum: `p' ≡ -(j + k)p`, `j ∈ S'`.  The label `q' + kq` has the momentum `p' + kp`
modulo `2πℤ^ι` (`torusMomentum_add_zsmul_sub_mem_cubicLattice`).  This is the fibre of a
composite of an operator which shifts the quasi-momenta by `kψ_q` with one that follows it
(`Representation.IsTwistedIntertwiningMap.blochFibre_comp`). -/
theorem map₂_shift (h : IsTorusSymbolOf S g M) (h' : IsTorusSymbolOf S' g' M') (k : ℤ)
    {φ : F → E → G} (hφ : Continuous (uncurry φ)) :
    IsTorusSymbolOf (S ∪ S'.image (· + k)) (fun K q' q ↦ φ (g' K (q' + k • q) q) (g K q' q))
      fun p' p ↦ φ (M' (p' + k • p) p) (M p' p) where
  periodic_left ℓ hℓ p' p := by
    rw [h.periodic_left ℓ hℓ, add_right_comm, h'.periodic_left ℓ hℓ]
  periodic_right ℓ hℓ p' p := by
    rw [h.periodic_right ℓ hℓ, h'.periodic_right ℓ hℓ, smul_add, ← add_assoc,
      h'.periodic_left _ (zsmul_mem hℓ k)]
  continuousOn := by
    set R := {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι |
      0 < momentumDist x.2 ∧ ∀ j ∈ S ∪ S'.image (· + k), 0 < momentumDist (x.1 + j • x.2)}
    have hM : ContinuousOn (fun x ↦ M x.1 x.2) R := h.continuousOn.mono fun x hx ↦
      ⟨hx.1, fun j hj ↦ hx.2 j (Finset.mem_union_left _ hj)⟩
    have hM' : ContinuousOn (fun x ↦ M' (x.1 + k • x.2) x.2) R := by
      refine h'.continuousOn.comp
        (f := fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (x.1 + k • x.2, x.2))
        (by fun_prop) fun x hx ↦ ⟨hx.1, fun j hj ↦ ?_⟩
      have := hx.2 (j + k) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))
      rwa [add_smul, add_comm (j • x.2), ← add_assoc] at this
    exact hφ.comp_continuousOn (hM'.prodMk hM)
  eventually_apply_torusMomentum := by
    filter_upwards [h.eventually_apply_torusMomentum, h'.eventually_apply_torusMomentum]
      with K hK hK' q hq q' hq'
    have hq'' : q' + k • q ∉ AddSubgroup.zmultiples q := fun h ↦
      hq' (by simpa using sub_mem h (zsmul_mem (AddSubgroup.mem_zmultiples q) k))
    have hℓ := torusMomentum_add_zsmul_sub_mem_cubicLattice q' q k
    rw [hK q hq q' hq', ← hK' q hq _ hq'', ← h'.periodic_left _ hℓ, add_sub_cancel]

/-- **Symbols add**: `M + M'` is a symbol of `g + g'`. -/
theorem add [Add E] [ContinuousAdd E] (h : IsTorusSymbolOf S g M) {g₁ : ∀ K : ℕ+, (ι → ZMod K) →
    (ι → ZMod K) → E} {M₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
    (h₁ : IsTorusSymbolOf S g₁ M₁) :
    IsTorusSymbolOf S (fun K q' q ↦ g K q' q + g₁ K q' q) (fun p' p ↦ M p' p + M₁ p' p) :=
  h.map₂ h₁ continuous_add

/-- **Symbols subtract**: `M - M'` is a symbol of `g - g'`. -/
theorem sub [Sub E] [ContinuousSub E] (h : IsTorusSymbolOf S g M) {g₁ : ∀ K : ℕ+, (ι → ZMod K) →
    (ι → ZMod K) → E} {M₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
    (h₁ : IsTorusSymbolOf S g₁ M₁) :
    IsTorusSymbolOf S (fun K q' q ↦ g K q' q - g₁ K q' q) (fun p' p ↦ M p' p - M₁ p' p) :=
  h.map₂ h₁ continuous_sub

/-- **Symbols negate**: `-M` is a symbol of `-g`. -/
theorem neg [Neg E] [ContinuousNeg E] (h : IsTorusSymbolOf S g M) :
    IsTorusSymbolOf S (fun K q' q ↦ -g K q' q) (fun p' p ↦ -M p' p) :=
  h.map continuous_neg

/-- **Symbols scale**: `r • M` is a symbol of `r • g`. -/
theorem const_smul {R : Type*} [SMul R E] [ContinuousConstSMul R E] (h : IsTorusSymbolOf S g M)
    (r : R) : IsTorusSymbolOf S (fun K q' q ↦ r • g K q' q) (fun p' p ↦ r • M p' p) :=
  h.map (continuous_const_smul r)

/-- **Finite sums of symbols are symbols.** -/
theorem sum [AddCommMonoid E] [ContinuousAdd E] {J : Type*} (s : Finset J)
    {g : J → ∀ K : ℕ+, (ι → ZMod K) → (ι → ZMod K) → E}
    {M : J → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
    (h : ∀ j ∈ s, IsTorusSymbolOf S (g j) (M j)) :
    IsTorusSymbolOf S (fun K q' q ↦ ∑ j ∈ s, g j K q' q) (fun p' p ↦ ∑ j ∈ s, M j p' p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const S (0 : E)
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- **A function into a finite product has a symbol when its components have.** -/
theorem pi {J : Type*} [Finite J] {F : J → Type*} [∀ j, TopologicalSpace (F j)]
    {g : ∀ K : ℕ+, (ι → ZMod K) → (ι → ZMod K) → ∀ j, F j}
    {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ∀ j, F j}
    (h : ∀ j, IsTorusSymbolOf S (fun K q' q ↦ g K q' q j) fun p' p ↦ M p' p j) :
    IsTorusSymbolOf S g M where
  periodic_left ℓ hℓ p' p := funext fun j ↦ (h j).periodic_left ℓ hℓ p' p
  periodic_right ℓ hℓ p' p := funext fun j ↦ (h j).periodic_right ℓ hℓ p' p
  continuousOn := continuousOn_pi.2 fun j ↦ (h j).continuousOn
  eventually_apply_torusMomentum := by
    filter_upwards [eventually_all.2 fun j ↦ (h j).eventually_apply_torusMomentum]
      with K hK q hq q' hq'
    exact funext fun j ↦ hK j q hq q' hq'

end IsTorusSymbolOf

end CoreLean.WilsonLoop
