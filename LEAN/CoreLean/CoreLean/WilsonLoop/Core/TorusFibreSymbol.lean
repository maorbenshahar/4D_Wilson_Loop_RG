import CoreLean.WilsonLoop.Core.FibreSymbol
import CoreLean.WilsonLoop.Core.TorusSymbol

/-!
# Symbols at every pair of labels of the tori

Supplement `S-sec:symbols` ("Symbols"): a symbol of a family `g_a(q', q)` of functions on the
labels of the tori `(ℤ/K_a)^ι` (`IsTorusSymbolAlong`) is asked to agree with `g` only at the
labels `q ≠ 0`, `q' ∉ ℤq`, off its singular points, where the one-loop integrands of
`S-lem:infinite-volume` are read.  The fibres of the operators of the levels at `U = 1`, and of
their vertices, are given on the large tori at **every** pair of labels by symbols continuous
everywhere: trigonometric polynomials for the local operators, and their composites, adjoints and
fibrewise inverses where the inverted symbol is invertible at every momentum.  The values of
these fibres at the labels `q = 0` or `q' ∈ ℤq` are needed: the second derivative of the
criticality map `F₂ = ΠJ` contains `DΠ(0)[ψ_{-q}u](DJ(0)ψ_q u')`, the fibre of a vertex at the
label `q' = q`.

This file names that reading: `M` is a **fibre symbol** of `g` (`IsTorusFibreSymbolAlong`) when it
is periodic modulo `2πℤ^ι` in both momenta, continuous, and eventually equal to `g_a(q', q)` at
the momenta of all the pairs of labels.  A fibre symbol is a symbol with any singular points
(`IsTorusFibreSymbolAlong.isTorusSymbolAlong`), so it feeds the calculus of the symbols
unchanged, and the fibre symbols of operators (`HasFibreSymbol`) are fibre symbols in either label
(`HasFibreSymbol.isTorusFibreSymbolAlong`, `HasFibreSymbol.isTorusFibreSymbolAlong_external`).

## Main definitions

* `IsTorusFibreSymbolAlong l K g M`: `M` is a fibre symbol of the family `g` of functions on the
  pairs of labels of the tori `(ℤ/K_a)^ι`, eventually along `l`.

## Main statements

* `IsTorusFibreSymbolAlong.isTorusSymbolAlong`: a fibre symbol is a symbol.
* `IsTorusFibreSymbolAlong.map`, `IsTorusFibreSymbolAlong.map₂`, `IsTorusFibreSymbolAlong.add`,
  `IsTorusFibreSymbolAlong.sum`, `IsTorusFibreSymbolAlong.pi`, …: fibre symbols are stable under
  continuous operations.
* `IsTorusFibreSymbolAlong.map₂_shift`, `IsTorusFibreSymbolAlong.shift`: fibre symbols compose
  along a shift `p' ↦ p' + kp` of the internal momentum.
* `HasFibreSymbol.isTorusFibreSymbolAlong`, `HasFibreSymbol.isTorusFibreSymbolAlong_external`: the
  fibre symbol of a family of operators, continuous and periodic, read at the internal or the
  external label.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.
-/

open Filter Function Representation AddAction
open scoped Real

namespace CoreLean.WilsonLoop

variable {ι : Type*} {E : Type*} [TopologicalSpace E]

section Symbol

variable {α : Type*} (l : Filter α) (K : α → ℕ)

/-- **`M` is a fibre symbol of the family `g` of functions on the pairs of labels of the tori**
(Supplement `S-sec:symbols`, "Symbols"): for tori `(ℤ/K_a)^ι` indexed by `a` along the filter
`l`, `M(p', p)` is periodic modulo `2πℤ^ι` in the internal momentum `p'` and in the external
momentum `p`, jointly continuous, and eventually along `l` it is `g_a(q', q)` at the momenta
`(p_{q'}, p_q)` (`torusMomentum`) of all the labels `q`, `q'` of the torus `(ℤ/K_a)^ι`.

Unlike a symbol (`IsTorusSymbolAlong`), which is read only at the labels `q ≠ 0`, `q' ∉ ℤq` and is
continuous only off its singular points, a fibre symbol determines `g` at every pair of labels.
It is a symbol with any set of singular points (`isTorusSymbolAlong`). -/
structure IsTorusFibreSymbolAlong (g : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E)
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E) : Prop where
  /-- `M` is periodic modulo `2π ℤ^ι` in the internal momentum. -/
  periodic_left : ∀ ℓ ∈ EuclideanSpace.cubicLattice ι π, ∀ p' p, M (p' + ℓ) p = M p' p
  /-- `M` is periodic modulo `2π ℤ^ι` in the external momentum. -/
  periodic_right : ∀ ℓ ∈ EuclideanSpace.cubicLattice ι π, ∀ p' p, M p' (p + ℓ) = M p' p
  /-- `M` is jointly continuous. -/
  continuous : Continuous (uncurry M)
  /-- Eventually along `l`, `M` is `g` at the momenta of all the pairs of labels. -/
  eventually_apply_torusMomentum : ∀ᶠ a in l, ∀ q q' : ι → ZMod (K a),
    M (torusMomentum q') (torusMomentum q) = g a q' q

namespace IsTorusFibreSymbolAlong

variable {l K} {F G : Type*} [TopologicalSpace F] [TopologicalSpace G]
  {g : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
  {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
  {g' : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → F}
  {M' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F}

/-- **A fibre symbol is a symbol**, with any set of singular points: it is continuous everywhere,
and agrees with the family at all the labels, among them those a symbol is read at. -/
theorem isTorusSymbolAlong [Fintype ι] (h : IsTorusFibreSymbolAlong l K g M) (S : Finset ℤ) :
    IsTorusSymbolAlong l K S g M where
  periodic_left := h.periodic_left
  periodic_right := h.periodic_right
  continuousOn := h.continuous.continuousOn
  eventually_apply_torusMomentum := by
    filter_upwards [h.eventually_apply_torusMomentum] with a ha q _ q' _ using ha q q'

/-- **At fixed momenta, a family with a fibre symbol is eventually the value of the symbol there**,
at all the labels of these momenta. -/
theorem eventually_apply_eq (h : IsTorusFibreSymbolAlong l K g M) (x y : EuclideanSpace ℝ ι) :
    ∀ᶠ a in l, ∀ q q' : ι → ZMod (K a), torusMomentum q = x → torusMomentum q' = y →
      g a q' q = M y x := by
  filter_upwards [h.eventually_apply_torusMomentum] with a ha q q' hx hy
  rw [← ha q q', hx, hy]

/-- **A fibre symbol of a family is a fibre symbol of every family with the same values.** -/
theorem congr (h : IsTorusFibreSymbolAlong l K g M)
    {g₁ : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
    (hg : ∀ a q' q, g a q' q = g₁ a q' q) {M₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
    (hM : ∀ p' p, M p' p = M₁ p' p) : IsTorusFibreSymbolAlong l K g₁ M₁ := by
  obtain rfl : g = g₁ := funext fun a ↦ funext fun q' ↦ funext (hg a q')
  obtain rfl : M = M₁ := funext fun p' ↦ funext (hM p')
  exact h

/-- **A fibre symbol of a family is a fibre symbol of every family with eventually the same
values** along `l`. -/
theorem congr' (h : IsTorusFibreSymbolAlong l K g M)
    {g₁ : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
    (hg : ∀ᶠ a in l, ∀ q' q, g a q' q = g₁ a q' q)
    {M₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
    (hM : ∀ p' p, M p' p = M₁ p' p) : IsTorusFibreSymbolAlong l K g₁ M₁ := by
  obtain rfl : M = M₁ := funext fun p' ↦ funext (hM p')
  exact
    { periodic_left := h.periodic_left
      periodic_right := h.periodic_right
      continuous := h.continuous
      eventually_apply_torusMomentum := by
        filter_upwards [h.eventually_apply_torusMomentum, hg] with a ha hga q q'
        rw [ha q q', hga] }

variable (l K) in
/-- **A constant is a fibre symbol of the constant family.** -/
theorem const (x : E) :
    IsTorusFibreSymbolAlong l K (fun _ _ _ ↦ x) fun (_ _ : EuclideanSpace ℝ ι) ↦ x where
  periodic_left _ _ _ _ := rfl
  periodic_right _ _ _ _ := rfl
  continuous := continuous_const
  eventually_apply_torusMomentum := .of_forall fun _ _ _ ↦ rfl

/-- **The image of a fibre symbol under a continuous map is a fibre symbol of the image.** -/
theorem map (h : IsTorusFibreSymbolAlong l K g M) {φ : E → F} (hφ : Continuous φ) :
    IsTorusFibreSymbolAlong l K (fun a q' q ↦ φ (g a q' q)) fun p' p ↦ φ (M p' p) where
  periodic_left ℓ hℓ p' p := by rw [h.periodic_left ℓ hℓ]
  periodic_right ℓ hℓ p' p := by rw [h.periodic_right ℓ hℓ]
  continuous := hφ.comp h.continuous
  eventually_apply_torusMomentum := by
    filter_upwards [h.eventually_apply_torusMomentum] with a ha q q'
    rw [ha q q']

/-- **The image of two fibre symbols under a continuous map of two variables is a fibre
symbol.** -/
theorem map₂ (h : IsTorusFibreSymbolAlong l K g M) (h' : IsTorusFibreSymbolAlong l K g' M')
    {φ : E → F → G} (hφ : Continuous (uncurry φ)) :
    IsTorusFibreSymbolAlong l K (fun a q' q ↦ φ (g a q' q) (g' a q' q))
      fun p' p ↦ φ (M p' p) (M' p' p) where
  periodic_left ℓ hℓ p' p := by rw [h.periodic_left ℓ hℓ, h'.periodic_left ℓ hℓ]
  periodic_right ℓ hℓ p' p := by rw [h.periodic_right ℓ hℓ, h'.periodic_right ℓ hℓ]
  continuous := hφ.comp (h.continuous.prodMk h'.continuous)
  eventually_apply_torusMomentum := by
    filter_upwards [h.eventually_apply_torusMomentum, h'.eventually_apply_torusMomentum]
      with a ha ha' q q'
    rw [ha q q', ha' q q']

/-- **Fibre symbols compose along a shift of the internal momentum** (Supplement
`S-sec:symbols`, "Symbols": the internal lines of the one-loop integrand are at the
quasi-momenta `p'` and `p' + p`).  If `M` is a fibre symbol of `g` and `M'` one of `g'`, then
`φ(M'(p' + kp, p), M(p', p))` is a fibre symbol of `φ(g'_a(q' + kq, q), g_a(q', q))`: the label
`q' + kq` has the momentum `p' + kp` modulo `2πℤ^ι`
(`torusMomentum_add_zsmul_sub_mem_cubicLattice`).  The fibre symbols have no singular points to
move, unlike symbols (`IsTorusSymbolAlong.map₂_shift`). -/
theorem map₂_shift [Finite ι] [∀ a, NeZero (K a)] (h : IsTorusFibreSymbolAlong l K g M)
    (h' : IsTorusFibreSymbolAlong l K g' M') (k : ℤ) {φ : F → E → G}
    (hφ : Continuous (uncurry φ)) :
    IsTorusFibreSymbolAlong l K (fun a q' q ↦ φ (g' a (q' + k • q) q) (g a q' q))
      fun p' p ↦ φ (M' (p' + k • p) p) (M p' p) where
  periodic_left ℓ hℓ p' p := by
    rw [h.periodic_left ℓ hℓ, add_right_comm, h'.periodic_left ℓ hℓ]
  periodic_right ℓ hℓ p' p := by
    rw [h.periodic_right ℓ hℓ, h'.periodic_right ℓ hℓ, smul_add, ← add_assoc,
      h'.periodic_left _ (zsmul_mem hℓ k)]
  continuous :=
    have := Fintype.ofFinite ι
    hφ.comp ((h'.continuous.comp
      (f := fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (x.1 + k • x.2, x.2))
      (by fun_prop)).prodMk h.continuous)
  eventually_apply_torusMomentum := by
    filter_upwards [h.eventually_apply_torusMomentum, h'.eventually_apply_torusMomentum]
      with a ha ha' q q'
    have hℓ := torusMomentum_add_zsmul_sub_mem_cubicLattice q' q k
    rw [ha q q', ← ha' q, ← h'.periodic_left _ hℓ, add_sub_cancel]

/-- **A fibre symbol read at a shifted internal momentum**: if `M` is a fibre symbol of `g`, then
`M(p' + kp, p)` is a fibre symbol of `g_a(q' + kq, q)` (`map₂_shift` with a constant). -/
theorem shift [Finite ι] [∀ a, NeZero (K a)] (h : IsTorusFibreSymbolAlong l K g M) (k : ℤ) :
    IsTorusFibreSymbolAlong l K (fun a q' q ↦ g a (q' + k • q) q)
      fun p' p ↦ M (p' + k • p) p :=
  (IsTorusFibreSymbolAlong.const l K ()).map₂_shift h k (φ := fun x (_ : Unit) ↦ x)
    continuous_fst

/-- **Fibre symbols add**: `M + M'` is a fibre symbol of `g + g'`. -/
theorem add [Add E] [ContinuousAdd E] (h : IsTorusFibreSymbolAlong l K g M)
    {g₁ : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
    {M₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E} (h₁ : IsTorusFibreSymbolAlong l K g₁ M₁) :
    IsTorusFibreSymbolAlong l K (fun a q' q ↦ g a q' q + g₁ a q' q)
      (fun p' p ↦ M p' p + M₁ p' p) :=
  h.map₂ h₁ continuous_add

/-- **Fibre symbols subtract**: `M - M'` is a fibre symbol of `g - g'`. -/
theorem sub [Sub E] [ContinuousSub E] (h : IsTorusFibreSymbolAlong l K g M)
    {g₁ : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
    {M₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E} (h₁ : IsTorusFibreSymbolAlong l K g₁ M₁) :
    IsTorusFibreSymbolAlong l K (fun a q' q ↦ g a q' q - g₁ a q' q)
      (fun p' p ↦ M p' p - M₁ p' p) :=
  h.map₂ h₁ continuous_sub

/-- **Fibre symbols negate**: `-M` is a fibre symbol of `-g`. -/
theorem neg [Neg E] [ContinuousNeg E] (h : IsTorusFibreSymbolAlong l K g M) :
    IsTorusFibreSymbolAlong l K (fun a q' q ↦ -g a q' q) (fun p' p ↦ -M p' p) :=
  h.map continuous_neg

/-- **Fibre symbols scale**: `r • M` is a fibre symbol of `r • g`. -/
theorem const_smul {R : Type*} [SMul R E] [ContinuousConstSMul R E]
    (h : IsTorusFibreSymbolAlong l K g M) (r : R) :
    IsTorusFibreSymbolAlong l K (fun a q' q ↦ r • g a q' q) (fun p' p ↦ r • M p' p) :=
  h.map (continuous_const_smul r)

/-- **Finite sums of fibre symbols are fibre symbols.** -/
theorem sum [AddCommMonoid E] [ContinuousAdd E] {J : Type*} (s : Finset J)
    {g : J → ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
    {M : J → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
    (h : ∀ j ∈ s, IsTorusFibreSymbolAlong l K (g j) (M j)) :
    IsTorusFibreSymbolAlong l K (fun a q' q ↦ ∑ j ∈ s, g j a q' q)
      (fun p' p ↦ ∑ j ∈ s, M j p' p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const l K (0 : E)
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- **A function into a finite product has a fibre symbol when its components have.** -/
theorem pi {J : Type*} [Finite J] {F : J → Type*} [∀ j, TopologicalSpace (F j)]
    {g : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → ∀ j, F j}
    {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ∀ j, F j}
    (h : ∀ j, IsTorusFibreSymbolAlong l K (fun a q' q ↦ g a q' q j) fun p' p ↦ M p' p j) :
    IsTorusFibreSymbolAlong l K g M where
  periodic_left ℓ hℓ p' p := funext fun j ↦ (h j).periodic_left ℓ hℓ p' p
  periodic_right ℓ hℓ p' p := funext fun j ↦ (h j).periodic_right ℓ hℓ p' p
  continuous := continuous_pi fun j ↦ (h j).continuous
  eventually_apply_torusMomentum := by
    filter_upwards [eventually_all.2 fun j ↦ (h j).eventually_apply_torusMomentum]
      with a ha q q'
    exact funext fun j ↦ ha j q q'

end IsTorusFibreSymbolAlong

end Symbol

/-! ### The fibre symbols of families of operators -/

section HasFibreSymbol

variable {α : Type*} {l : Filter α} {d : ℕ} {K : α → ℕ} [∀ a, NeZero (K a)]
  {D D' V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [TopologicalSpace ((D → V) →ₗ[ℂ] (D' → W))] {X Y : α → Type*}
  [∀ a, AddAction (Fin d → ZMod (K a)) (X a)] [∀ a, AddAction (Fin d → ZMod (K a)) (Y a)]
  {c : ∀ a, FundamentalChart (Fin d → ZMod (K a)) D (X a)}
  {c' : ∀ a, FundamentalChart (Fin d → ZMod (K a)) D' (Y a)}
  {T : ∀ a, (X a → V) →ₗ[ℂ] (Y a → W)} {s : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)}

/-- **The fibre symbol of a family of operators, read at the internal label**: if the fibres of
`T_a` at the plane waves have the symbol `s` (`HasFibreSymbol`), continuous and periodic, then
`s(p')` is a fibre symbol of the fibres at the plane wave of the internal label `q'`. -/
theorem HasFibreSymbol.isTorusFibreSymbolAlong (h : HasFibreSymbol l c c' T s)
    (hper : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin d) π, ∀ p, s (p + ℓ) = s p)
    (hcont : Continuous s) :
    IsTorusFibreSymbolAlong l K (fun a q' _ ↦ blochFibre (c a) (c' a) (planeWave q') (T a))
      fun p' _ ↦ s p' where
  periodic_left ℓ hℓ p' _ := hper ℓ hℓ p'
  periodic_right _ _ _ _ := rfl
  continuous := hcont.comp continuous_fst
  eventually_apply_torusMomentum := by
    filter_upwards [h] with a ha _ q'
    exact (ha q').symm

/-- **The fibre symbol of a family of operators, read at the external label**: if the fibres of
`T_a` at the plane waves have the symbol `s` (`HasFibreSymbol`), continuous and periodic, then
`s(p)` is a fibre symbol of the fibres at the plane wave of the external label `q`. -/
theorem HasFibreSymbol.isTorusFibreSymbolAlong_external (h : HasFibreSymbol l c c' T s)
    (hper : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin d) π, ∀ p, s (p + ℓ) = s p)
    (hcont : Continuous s) :
    IsTorusFibreSymbolAlong l K (fun a _ q ↦ blochFibre (c a) (c' a) (planeWave q) (T a))
      fun _ p ↦ s p where
  periodic_left _ _ _ _ := rfl
  periodic_right ℓ hℓ _ p := hper ℓ hℓ p
  continuous := hcont.comp continuous_snd
  eventually_apply_torusMomentum := by
    filter_upwards [h] with a ha q _
    exact (ha q).symm

end HasFibreSymbol

end CoreLean.WilsonLoop
