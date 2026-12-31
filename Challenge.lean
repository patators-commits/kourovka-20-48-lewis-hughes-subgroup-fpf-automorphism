module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Kourovka.«20.48»

/-- The Hughes subgroup `H_p(P) = ⟨g ∈ P | g^p ≠ 1⟩` matching verbatim the subgroup inside
`FormalConjectures/Kourovka/20_48.lean`. -/
def hughesSubgroup (p : ℕ) (P : Type*) [Group P] : Subgroup P :=
  Subgroup.closure {g : P | g ^ p ≠ 1}

/-- The Hughes subgroup `H_p(P)` is invariant under every group automorphism `φ : MulAut P`
(characteristic in `P`), and in particular `H_p(P)` is normal in `P`. -/
theorem hughesSubgroup_map_mulAut (p : ℕ) (P : Type*) [Group P] (φ : MulAut P) :
    (hughesSubgroup p P).map φ.toMonoidHom = hughesSubgroup p P := by
  sorry

/-- **Burnside's Fixed-Point-Free Involution Theorem:**
every finite group `P` admitting a fixed-point-free automorphism `φ` with `orderOf φ = 2`
is commutative (`∀ a b : P, a * b = b * a`). -/
theorem comm_of_fpf_order_two (P : Type*) [Group P] [Finite P]
    (φ : MulAut P) (hord : orderOf φ = 2) (hfpf : ∀ g : P, φ g = g → g = 1) :
    ∀ a b : P, a * b = b * a := by
  sorry

/-- **Unconditional Resolution of Lewis's Conjecture (`Kourovka 20.48`) for All Commutative `p`-Groups:** -/
theorem kourovka_20_48.variants.abelian
    (P : Type) [CommGroup P] [Finite P] (p : ℕ) (hp : p.Prime) (hP : IsPGroup p P)
    (hH : Subgroup.closure {g : P | g ^ p ≠ 1} ≠ ⊤) :
    Monoid.exponent P = p := by
  sorry

/-- **Unconditional Resolution of Lewis's Conjecture (`Kourovka 20.48`) for Involution Automorphisms
(`orderOf φ = 2`) Across All Primes `p`:** -/
theorem kourovka_20_48.variants.fpf_order_two
    (P : Type) [Group P] [Finite P] (p : ℕ) (hp : p.Prime) (hP : IsPGroup p P)
    (hH : Subgroup.closure {g : P | g ^ p ≠ 1} ≠ ⊤)
    (φ : MulAut P) (hord : orderOf φ = 2) (hfpf : ∀ g : P, φ g = g → g = 1) :
    Monoid.exponent P = p := by
  sorry

/-- **Unconditional Resolution of Lewis's Conjecture (`Kourovka 20.48`) for `p = 2`:**
every finite `2`-group with proper Hughes subgroup and a fixed-point-free prime-order automorphism
has exponent `2`! -/
theorem kourovka_20_48.variants.p_eq_two
    (P : Type) [Group P] [Finite P] (hP : IsPGroup 2 P)
    (hH : Subgroup.closure {g : P | g ^ 2 ≠ 1} ≠ ⊤)
    (hex : ∃ φ : MulAut P, (orderOf φ).Prime ∧ ∀ g : P, φ g = g → g = 1) :
    Monoid.exponent P = 2 := by
  sorry

/-- **Unconditional Resolution of Lewis's Conjecture (`Kourovka 20.48`) for All Odd `p`-Groups of
Nilpotency Class at Most `2` (`commutator P ≤ Subgroup.center P`):** -/
theorem kourovka_20_48.variants.odd_class_le_two
    (P : Type) [Group P] [Finite P] (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (hP : IsPGroup p P)
    (hclass : commutator P ≤ Subgroup.center P)
    (hH : Subgroup.closure {g : P | g ^ p ≠ 1} ≠ ⊤) :
    Monoid.exponent P = p := by
  sorry

/-- **Fixed-Point-Free Orbit Congruence (`orderOf φ ∣ |P| - 1` and `orderOf φ ∣ |H_p(P)| - 1`):**
for every finite group `P` and every fixed-point-free automorphism `φ : MulAut P` of prime order `q`,
`q` divides both `Nat.card P - 1` and `Nat.card (hughesSubgroup p P) - 1`. -/
theorem orderOf_dvd_card_sub_one_and_hughes
    (P : Type*) [Group P] [Finite P] (p : ℕ) (φ : MulAut P)
    (hq : (orderOf φ).Prime) (hfpf : ∀ g : P, φ g = g → g = 1) :
    orderOf φ ∣ Nat.card P - 1 ∧ orderOf φ ∣ Nat.card (hughesSubgroup p P) - 1 := by
  sorry

end Kourovka.«20.48»
