import Mathlib.Algebra.Group.ForwardDiff

/-!
# The central second difference

For a function `f : M → G` from an additive group to an additive commutative group, the central
second difference of `f` at `x` with step `h` is
`δ²_h f(x) = f (x + h) + f (x - h) - 2 f(x)`.
It is the second forward difference `Δ_[h]^[2] f` of Mathlib (`Mathlib.Algebra.Group.ForwardDiff`)
taken at `x - h`, centred at `x`; it is even in the step, and linear in `f`.

## Main definitions

* `secondCentralDiff h f x`: `f (x + h) + f (x - h) - 2 • f x`.

## Main statements

* `secondCentralDiff_eq_fwdDiff_iter`: `δ²_h f(x) = Δ_[h]^[2] f (x - h)`.
* `secondCentralDiff_neg_step`: `δ²_{-h} f = δ²_h f`.
* the linearity of `f ↦ δ²_h f` (`secondCentralDiff_add`, `secondCentralDiff_const_smul`, ...).

## References

* Balaban supplement, proof of `lem:infrared`: the second difference
  `Δ²G(ℓ) = G(ℓ, ξ) + G(ℓ, -ξ) - 2 G(ℓ, 0)` in the step `ξ`, at the base point `0`.
-/

open fwdDiff

variable {M G : Type*}

section AddGroup

variable [AddGroup M] [AddCommGroup G]

/-- **The central second difference** `f (x + h) + f (x - h) - 2 • f x` of `f` at `x`, with
step `h`. -/
def secondCentralDiff (h : M) (f : M → G) (x : M) : G :=
  f (x + h) + f (x - h) - 2 • f x

theorem secondCentralDiff_apply (h : M) (f : M → G) (x : M) :
    secondCentralDiff h f x = f (x + h) + f (x - h) - 2 • f x :=
  rfl

@[simp]
theorem secondCentralDiff_zero_step (f : M → G) : secondCentralDiff 0 f = 0 := by
  ext x
  simp [secondCentralDiff, two_nsmul]

/-- The central second difference is even in the step. -/
@[simp]
theorem secondCentralDiff_neg_step (h : M) (f : M → G) :
    secondCentralDiff (-h) f = secondCentralDiff h f := by
  ext x
  rw [secondCentralDiff, secondCentralDiff, sub_neg_eq_add, ← sub_eq_add_neg, add_comm (f (x - h))]

@[simp]
theorem secondCentralDiff_zero (h : M) : secondCentralDiff h (0 : M → G) = 0 := by
  ext x
  simp [secondCentralDiff]

@[simp]
theorem secondCentralDiff_const (h : M) (g : G) : secondCentralDiff h (fun _ : M ↦ g) = 0 := by
  ext x
  simp [secondCentralDiff, two_nsmul]

@[simp]
theorem secondCentralDiff_add (h : M) (f g : M → G) :
    secondCentralDiff h (f + g) = secondCentralDiff h f + secondCentralDiff h g := by
  ext x
  simp only [secondCentralDiff, Pi.add_apply, nsmul_add]
  abel

@[simp]
theorem secondCentralDiff_neg (h : M) (f : M → G) :
    secondCentralDiff h (-f) = -secondCentralDiff h f := by
  ext x
  simp only [secondCentralDiff, Pi.neg_apply, smul_neg]
  abel

@[simp]
theorem secondCentralDiff_sub (h : M) (f g : M → G) :
    secondCentralDiff h (f - g) = secondCentralDiff h f - secondCentralDiff h g := by
  rw [sub_eq_add_neg, secondCentralDiff_add, secondCentralDiff_neg, ← sub_eq_add_neg]

@[simp]
theorem secondCentralDiff_const_smul {R : Type*} [Monoid R] [DistribMulAction R G] (h : M) (r : R)
    (f : M → G) : secondCentralDiff h (r • f) = r • secondCentralDiff h f := by
  ext x
  simp only [secondCentralDiff, Pi.smul_apply, smul_sub, smul_add, smul_comm r (2 : ℕ)]

@[simp]
theorem secondCentralDiff_finsetSum {ι : Type*} (s : Finset ι) (h : M) (f : ι → M → G) :
    secondCentralDiff h (∑ i ∈ s, f i) = ∑ i ∈ s, secondCentralDiff h (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, secondCentralDiff_add, ih]

end AddGroup

/-- **The central second difference is a second forward difference**:
`f (x + h) + f (x - h) - 2 f(x) = Δ_[h]^[2] f (x - h)`. -/
theorem secondCentralDiff_eq_fwdDiff_iter [AddCommGroup M] [AddCommGroup G] (h : M) (f : M → G)
    (x : M) : secondCentralDiff h f x = (Δ_[h]^[2] f) (x - h) := by
  simp [secondCentralDiff, fwdDiff, two_nsmul]
  abel
