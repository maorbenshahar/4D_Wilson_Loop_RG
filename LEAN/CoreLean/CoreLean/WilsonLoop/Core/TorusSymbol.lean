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

The tori need not be all the tori `(ℤ/K)^d`, `K : ℕ+`: the quantities of the levels of the chain
of lattices of `S-prop:top-level` and `S-prop:current-terms` are given on the tori of the chain,
whose sides `K_m` grow along the chain.  So the symbol is defined for a family of tori
`(ℤ/K_a)^d` indexed along a filter (`IsTorusSymbolAlong l K`), and `IsTorusSymbolOf` is the family
of all the tori.

The momenta of the labels of the tori are dense, so the periodicity and the continuity determine
`M` off the singular points from these values, and the properties of `M` used by
`S-lem:infinite-volume` (`IsInfiniteVolumeIntegrand`) are properties of the family `g`: this
uniqueness is `IsTorusSymbolOf.eqOn`, with its consequence
`IsTorusSymbolOf.isInfiniteVolumeIntegrand_iff` (`Core/TorusSymbolUnique.lean`).

## Main definitions

* `IsTorusSymbolAlong l K S g M`: `M` is a symbol of the family `g` of functions on the labels of
  the tori `(ℤ/K_a)^d`, eventually along `l`, with singular points `p' ≡ -kp`, `k ∈ S`.
* `IsTorusSymbolOf S g M`: the same for all the tori `(ℤ/K)^d`, `K : ℕ+`.
* `torusSymbolRegularSet S`: the regular set `{(p', p) | p ≢ 0, p' ≢ -kp, k ∈ S}` of a symbol.

## Main statements

* `IsTorusSymbolAlong.map`, `IsTorusSymbolAlong.map₂`, `IsTorusSymbolAlong.add`,
  `IsTorusSymbolAlong.sum`, `IsTorusSymbolAlong.pi`, …: symbols are stable under continuous
  operations.
* `IsTorusSymbolAlong.eventually_apply_eq`, `IsTorusSymbolAlong.eventually_norm_le`: at fixed
  momenta off the singular points, the family is eventually the value of its symbol there, hence
  bounded.
* `IsTorusSymbolAlong.map₂_union`: the image of two symbols with different singular points, with
  the singular points of both.
* `IsTorusSymbolAlong.map₂_shift`: symbols compose along a shift `p' ↦ p' + kp` of the internal
  momentum, the singular points of the second moving by `-k`; `IsTorusSymbolAlong.shift`: a symbol
  read at a shifted internal momentum.

The sums over the fibres of a family with a symbol are the means of the symbol over the momenta
of the tori: `IsTorusSymbolAlong.eventually_torusMean_eq` (`Core/BlochFibreIntegrand.lean`).

## References

* Supplement `S-sec:symbols` ("Symbols"), `S-lem:infinite-volume`.
-/

open Filter Function
open scoped Real

namespace CoreLean.WilsonLoop

variable {ι : Type*} [Fintype ι] {E : Type*} [TopologicalSpace E]

variable {α : Type*} (l : Filter α) (K : α → ℕ)

/-- **The regular set of a symbol with the singular points `S`**: the pairs of momenta `(p', p)`
with `p ≢ 0` and `p' ≢ -kp` for `k ∈ S`, modulo `2π`, where a symbol (`IsTorusSymbolAlong`) is
continuous.  It is `regularPairs S {p | p ≢ 0}` of `S-lem:infinite-volume`
(`Core/InfiniteVolumeIntegrand.lean`). -/
def torusSymbolRegularSet (S : Finset ℤ) : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  {x | 0 < momentumDist x.2 ∧ ∀ k ∈ S, 0 < momentumDist (x.1 + k • x.2)}

@[simp]
theorem mem_torusSymbolRegularSet {S : Finset ℤ} {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} :
    x ∈ torusSymbolRegularSet S ↔
      0 < momentumDist x.2 ∧ ∀ k ∈ S, 0 < momentumDist (x.1 + k • x.2) :=
  Iff.rfl

theorem torusSymbolRegularSet_anti {S S' : Finset ℤ} (hS : S ⊆ S') :
    (torusSymbolRegularSet S' : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) ⊆
      torusSymbolRegularSet S :=
  fun _ hx ↦ ⟨hx.1, fun k hk ↦ hx.2 k (hS hk)⟩

/-- Where `0` is a singular point, the internal momentum of a regular pair is `≢ 0`. -/
theorem momentumDist_fst_pos_of_mem_torusSymbolRegularSet {S : Finset ℤ} (hS : 0 ∈ S)
    {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hx : x ∈ torusSymbolRegularSet S) :
    0 < momentumDist x.1 := by
  simpa using hx.2 0 hS

/-- **`M` is a symbol of the family `g` of functions on the labels of a family of tori**
(Supplement `S-sec:symbols`, "Symbols": the integrand `𝓜(p', p)` of a quantity given on each
torus, "whose symbols do not depend on `K`"): for tori `(ℤ/K_a)^ι` indexed by `a` along the filter
`l`, `M(p', p)` is periodic modulo `2π ℤ^ι` in the internal momentum `p'` and in the external
momentum `p`, continuous where `p ≢ 0` and `p' ≢ -kp` for `k ∈ S` modulo `2π`, and eventually
along `l` it is `g_a(q', q)` at the momenta `(p_{q'}, p_q)` (`torusMomentum`) of the labels `q ≠ 0`
and `q' ∉ ℤq` of the torus `(ℤ/K_a)^ι`.

The family of all the tori, `K : ℕ+` along `atTop`, is `IsTorusSymbolOf`; the tori of a chain of
lattices, whose sides grow along the chain, are another.  The regular set is that of
`IsInfiniteVolumeIntegrand S`. -/
structure IsTorusSymbolAlong (S : Finset ℤ) (g : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E)
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E) : Prop where
  /-- `M` is periodic modulo `2π ℤ^ι` in the internal momentum. -/
  periodic_left : ∀ ℓ ∈ EuclideanSpace.cubicLattice ι π, ∀ p' p, M (p' + ℓ) p = M p' p
  /-- `M` is periodic modulo `2π ℤ^ι` in the external momentum. -/
  periodic_right : ∀ ℓ ∈ EuclideanSpace.cubicLattice ι π, ∀ p' p, M p' (p + ℓ) = M p' p
  /-- `M` is jointly continuous where `p ≢ 0` and `p' ≢ -kp` for `k ∈ S`, modulo `2π`
  (`continuousOn_torusSymbolRegularSet`). -/
  continuousOn : ContinuousOn (uncurry M)
    {x | 0 < momentumDist x.2 ∧ ∀ k ∈ S, 0 < momentumDist (x.1 + k • x.2)}
  /-- Eventually along `l`, `M` is `g` at the momenta of the labels `q ≠ 0`, `q' ∉ ℤq`. -/
  eventually_apply_torusMomentum : ∀ᶠ a in l, ∀ q : ι → ZMod (K a), q ≠ 0 →
    ∀ q' ∉ AddSubgroup.zmultiples q, M (torusMomentum q') (torusMomentum q) = g a q' q

/-- **`M` is a symbol of the family `g` of functions on the labels of the tori** `(ℤ/K)^ι`, on the
tori of large side (`IsTorusSymbolAlong` for the family of all the tori, `K : ℕ+` along `atTop`):
`M(p', p)` is periodic, continuous off its singular points, and on the tori of large side it is
`g_K(q', q)` at the momenta `(p_{q'}, p_q)` of the labels `q ≠ 0` and `q' ∉ ℤq`. -/
abbrev IsTorusSymbolOf (S : Finset ℤ) (g : ∀ K : ℕ+, (ι → ZMod K) → (ι → ZMod K) → E)
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E) : Prop :=
  IsTorusSymbolAlong atTop (fun K : ℕ+ ↦ (K : ℕ)) S g M

namespace IsTorusSymbolAlong

variable {l K} {S S' : Finset ℤ} {F G : Type*} [TopologicalSpace F] [TopologicalSpace G]
  {g : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
  {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
  {g' : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → F}
  {M' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F}

/-- A symbol is continuous on its regular set (the field `continuousOn`, read on the named set). -/
theorem continuousOn_torusSymbolRegularSet (h : IsTorusSymbolAlong l K S g M) :
    ContinuousOn (uncurry M) (torusSymbolRegularSet S) :=
  h.continuousOn

/-- **At fixed momenta, a family with a symbol is eventually the value of the symbol there**
(Supplement `S-sec:symbols`, "Symbols": the integrands "whose symbols do not depend on `K`"): if
`M` is a symbol of `g` along `l`, then eventually `g_a(q', q) = M(y, x)` at all the labels `q ≠ 0`
and `q' ∉ ℤq` of momenta `x` and `y`. -/
theorem eventually_apply_eq (h : IsTorusSymbolAlong l K S g M) (x y : EuclideanSpace ℝ ι) :
    ∀ᶠ a in l, ∀ q q' : ι → ZMod (K a), q ≠ 0 → q' ∉ AddSubgroup.zmultiples q →
      torusMomentum q = x → torusMomentum q' = y → g a q' q = M y x := by
  filter_upwards [h.eventually_apply_torusMomentum] with a ha q q' hq hq' hx hy
  rw [← ha q hq q' hq', hx, hy]

/-- **A family with a symbol is eventually bounded at fixed momenta** off the singular points, by
the norm of the symbol there (`eventually_apply_eq`). -/
theorem eventually_norm_le [Norm E] (h : IsTorusSymbolAlong l K S g M) (x y : EuclideanSpace ℝ ι) :
    ∀ᶠ a in l, ∀ q q' : ι → ZMod (K a), q ≠ 0 → q' ∉ AddSubgroup.zmultiples q →
      torusMomentum q = x → torusMomentum q' = y → ‖g a q' q‖ ≤ ‖M y x‖ := by
  filter_upwards [h.eventually_apply_eq x y] with a ha q q' hq hq' hx hy
  rw [ha q q' hq hq' hx hy]

/-- **A symbol is a symbol with more singular points.** -/
theorem mono (h : IsTorusSymbolAlong l K S g M) (hS : S ⊆ S') :
    IsTorusSymbolAlong l K S' g M where
  periodic_left := h.periodic_left
  periodic_right := h.periodic_right
  continuousOn := h.continuousOn.mono (torusSymbolRegularSet_anti hS)
  eventually_apply_torusMomentum := h.eventually_apply_torusMomentum

/-- **A symbol of a family is a symbol of every family with the same values.** -/
theorem congr (h : IsTorusSymbolAlong l K S g M)
    {g₁ : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
    (hg : ∀ a q' q, g a q' q = g₁ a q' q) {M₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
    (hM : ∀ p' p, M p' p = M₁ p' p) : IsTorusSymbolAlong l K S g₁ M₁ := by
  obtain rfl : g = g₁ := funext fun a ↦ funext fun q' ↦ funext (hg a q')
  obtain rfl : M = M₁ := funext fun p' ↦ funext (hM p')
  exact h

/-- **A symbol of a family is a symbol of every family with eventually the same values** along
`l`. -/
theorem congr' (h : IsTorusSymbolAlong l K S g M)
    {g₁ : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
    (hg : ∀ᶠ a in l, ∀ q' q, g a q' q = g₁ a q' q)
    {M₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
    (hM : ∀ p' p, M p' p = M₁ p' p) : IsTorusSymbolAlong l K S g₁ M₁ := by
  obtain rfl : M = M₁ := funext fun p' ↦ funext (hM p')
  exact
    { periodic_left := h.periodic_left
      periodic_right := h.periodic_right
      continuousOn := h.continuousOn
      eventually_apply_torusMomentum := by
        filter_upwards [h.eventually_apply_torusMomentum, hg] with a ha hga q hq q' hq'
        rw [ha q hq q' hq', hga] }

/-- **A constant is a symbol of the constant family.** -/
theorem const (S : Finset ℤ) (x : E) :
    IsTorusSymbolAlong l K S (fun _ _ _ ↦ x) fun (_ _ : EuclideanSpace ℝ ι) ↦ x where
  periodic_left _ _ _ _ := rfl
  periodic_right _ _ _ _ := rfl
  continuousOn := continuousOn_const
  eventually_apply_torusMomentum := .of_forall fun _ _ _ _ _ ↦ rfl

/-- **The image of a symbol under a continuous map is a symbol of the image.** -/
theorem map (h : IsTorusSymbolAlong l K S g M) {φ : E → F} (hφ : Continuous φ) :
    IsTorusSymbolAlong l K S (fun a q' q ↦ φ (g a q' q)) fun p' p ↦ φ (M p' p) where
  periodic_left ℓ hℓ p' p := by rw [h.periodic_left ℓ hℓ]
  periodic_right ℓ hℓ p' p := by rw [h.periodic_right ℓ hℓ]
  continuousOn := hφ.comp_continuousOn h.continuousOn
  eventually_apply_torusMomentum := by
    filter_upwards [h.eventually_apply_torusMomentum] with a hK q hq q' hq'
    rw [hK q hq q' hq']

/-- **The image of two symbols under a continuous map of two variables is a symbol.** -/
theorem map₂ (h : IsTorusSymbolAlong l K S g M) (h' : IsTorusSymbolAlong l K S g' M')
    {φ : E → F → G} (hφ : Continuous (uncurry φ)) :
    IsTorusSymbolAlong l K S (fun a q' q ↦ φ (g a q' q) (g' a q' q))
      fun p' p ↦ φ (M p' p) (M' p' p) where
  periodic_left ℓ hℓ p' p := by rw [h.periodic_left ℓ hℓ, h'.periodic_left ℓ hℓ]
  periodic_right ℓ hℓ p' p := by rw [h.periodic_right ℓ hℓ, h'.periodic_right ℓ hℓ]
  continuousOn := hφ.comp_continuousOn (h.continuousOn.prodMk h'.continuousOn)
  eventually_apply_torusMomentum := by
    filter_upwards [h.eventually_apply_torusMomentum, h'.eventually_apply_torusMomentum]
      with a hK hK' q hq q' hq'
    rw [hK q hq q' hq', hK' q hq q' hq']

/-- **The image of two symbols with different singular points under a continuous map of two
variables is a symbol** (Supplement `S-sec:symbols`, "Symbols"): if `M` is a symbol of `g` with
the singular points of `S` and `M'` one of `g'` with those of `S'`, then `φ(M'(p', p), M(p', p))`
is a symbol of `φ(g'_a(q', q), g_a(q', q))` with the singular points of `S ∪ S'`.  The order of
the arguments is that of `IsTorusSymbolAlong.map₂_shift`, of which this is the case of no shift:
`g` is the first factor of a composite, `g'` the second. -/
theorem map₂_union (h : IsTorusSymbolAlong l K S g M) (h' : IsTorusSymbolAlong l K S' g' M')
    {φ : F → E → G} (hφ : Continuous (uncurry φ)) :
    IsTorusSymbolAlong l K (S ∪ S') (fun a q' q ↦ φ (g' a q' q) (g a q' q))
      fun p' p ↦ φ (M' p' p) (M p' p) :=
  (h'.mono Finset.subset_union_right).map₂ (h.mono Finset.subset_union_left) hφ

/-- **Symbols compose along a shift of the internal momentum** (Supplement `S-sec:symbols`,
"Symbols": the internal lines of the one-loop integrand are at the quasi-momenta `p'` and
`p' + p`).  If `M` is a symbol of `g` and `M'` one of `g'`, then `φ(M'(p' + kp, p), M(p', p))` is
a symbol of `φ(g'_a(q' + kq, q), g_a(q', q))`, singular where `M` is and where `M'` is at the
shifted momentum: `p' ≡ -(j + k)p`, `j ∈ S'`.  The label `q' + kq` has the momentum `p' + kp`
modulo `2πℤ^ι` (`torusMomentum_add_zsmul_sub_mem_cubicLattice`).  This is the fibre of a
composite of an operator which shifts the quasi-momenta by `kψ_q` with one that follows it
(`Representation.IsTwistedIntertwiningMap.blochFibre_comp`). -/
theorem map₂_shift [∀ a, NeZero (K a)] (h : IsTorusSymbolAlong l K S g M)
    (h' : IsTorusSymbolAlong l K S' g' M') (k : ℤ) {φ : F → E → G} (hφ : Continuous (uncurry φ)) :
    IsTorusSymbolAlong l K (S ∪ S'.image (· + k))
      (fun a q' q ↦ φ (g' a (q' + k • q) q) (g a q' q))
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
      have := hx.2 (j + k)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))
      rwa [add_smul, add_comm (j • x.2), ← add_assoc] at this
    exact hφ.comp_continuousOn (hM'.prodMk hM)
  eventually_apply_torusMomentum := by
    filter_upwards [h.eventually_apply_torusMomentum, h'.eventually_apply_torusMomentum]
      with a hK hK' q hq q' hq'
    have hq'' : q' + k • q ∉ AddSubgroup.zmultiples q := fun h ↦
      hq' (by simpa using sub_mem h (zsmul_mem (AddSubgroup.mem_zmultiples q) k))
    have hℓ := torusMomentum_add_zsmul_sub_mem_cubicLattice q' q k
    rw [hK q hq q' hq', ← hK' q hq _ hq'', ← h'.periodic_left _ hℓ, add_sub_cancel]

/-- **A symbol read at a shifted internal momentum**: if `M` is a symbol of `g`, then
`M(p' + kp, p)` is a symbol of `g_a(q' + kq, q)`, singular at the shifted singular points
(`IsTorusSymbolAlong.map₂_shift` with a constant). -/
theorem shift [∀ a, NeZero (K a)] (h : IsTorusSymbolAlong l K S g M) (k : ℤ) :
    IsTorusSymbolAlong l K (S.image (· + k)) (fun a q' q ↦ g a (q' + k • q) q)
      fun p' p ↦ M (p' + k • p) p := by
  simpa only [Finset.empty_union] using
    (IsTorusSymbolAlong.const (l := l) (K := K) ∅ ()).map₂_shift h k
      (φ := fun x (_ : Unit) ↦ x) continuous_fst

/-- **Symbols add**: `M + M'` is a symbol of `g + g'`. -/
theorem add [Add E] [ContinuousAdd E] (h : IsTorusSymbolAlong l K S g M)
    {g₁ : ∀ a, (ι → ZMod (K a)) →
    (ι → ZMod (K a)) → E} {M₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
    (h₁ : IsTorusSymbolAlong l K S g₁ M₁) :
    IsTorusSymbolAlong l K S (fun a q' q ↦ g a q' q + g₁ a q' q)
      (fun p' p ↦ M p' p + M₁ p' p) :=
  h.map₂ h₁ continuous_add

/-- **Symbols subtract**: `M - M'` is a symbol of `g - g'`. -/
theorem sub [Sub E] [ContinuousSub E] (h : IsTorusSymbolAlong l K S g M)
    {g₁ : ∀ a, (ι → ZMod (K a)) →
    (ι → ZMod (K a)) → E} {M₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
    (h₁ : IsTorusSymbolAlong l K S g₁ M₁) :
    IsTorusSymbolAlong l K S (fun a q' q ↦ g a q' q - g₁ a q' q)
      (fun p' p ↦ M p' p - M₁ p' p) :=
  h.map₂ h₁ continuous_sub

/-- **Symbols negate**: `-M` is a symbol of `-g`. -/
theorem neg [Neg E] [ContinuousNeg E] (h : IsTorusSymbolAlong l K S g M) :
    IsTorusSymbolAlong l K S (fun a q' q ↦ -g a q' q) (fun p' p ↦ -M p' p) :=
  h.map continuous_neg

/-- **Symbols scale**: `r • M` is a symbol of `r • g`. -/
theorem const_smul {R : Type*} [SMul R E] [ContinuousConstSMul R E]
    (h : IsTorusSymbolAlong l K S g M) (r : R) :
    IsTorusSymbolAlong l K S (fun a q' q ↦ r • g a q' q) (fun p' p ↦ r • M p' p) :=
  h.map (continuous_const_smul r)

/-- **Finite sums of symbols are symbols.** -/
theorem sum [AddCommMonoid E] [ContinuousAdd E] {J : Type*} (s : Finset J)
    {g : J → ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
    {M : J → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
    (h : ∀ j ∈ s, IsTorusSymbolAlong l K S (g j) (M j)) :
    IsTorusSymbolAlong l K S (fun a q' q ↦ ∑ j ∈ s, g j a q' q)
      (fun p' p ↦ ∑ j ∈ s, M j p' p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const S (0 : E)
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- **A function into a finite product has a symbol when its components have.** -/
theorem pi {J : Type*} [Finite J] {F : J → Type*} [∀ j, TopologicalSpace (F j)]
    {g : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → ∀ j, F j}
    {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ∀ j, F j}
    (h : ∀ j, IsTorusSymbolAlong l K S (fun a q' q ↦ g a q' q j) fun p' p ↦ M p' p j) :
    IsTorusSymbolAlong l K S g M where
  periodic_left ℓ hℓ p' p := funext fun j ↦ (h j).periodic_left ℓ hℓ p' p
  periodic_right ℓ hℓ p' p := funext fun j ↦ (h j).periodic_right ℓ hℓ p' p
  continuousOn := continuousOn_pi.2 fun j ↦ (h j).continuousOn
  eventually_apply_torusMomentum := by
    filter_upwards [eventually_all.2 fun j ↦ (h j).eventually_apply_torusMomentum]
      with a hK q hq q' hq'
    exact funext fun j ↦ hK j q hq q' hq'

end IsTorusSymbolAlong

end CoreLean.WilsonLoop
