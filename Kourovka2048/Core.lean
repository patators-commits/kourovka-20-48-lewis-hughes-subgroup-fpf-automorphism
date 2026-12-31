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
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap, hughesSubgroup, Subgroup.closure_le]
    intro x hx
    exact Subgroup.subset_closure fun h => hx (φ.injective (by rw [map_pow, map_one]; exact h))
  · rw [hughesSubgroup, Subgroup.closure_le]
    intro x hx
    refine ⟨φ.symm x, Subgroup.subset_closure fun h => hx ?_, φ.apply_symm_apply x⟩
    have h' := congrArg φ h
    rwa [map_pow, map_one, φ.apply_symm_apply] at h'

lemma fpf_surjective {P : Type*} [Group P] [Finite P] (φ : MulAut P)
    (hfpf : ∀ g : P, φ g = g → g = 1) :
    Function.Surjective (fun x : P => x⁻¹ * φ x) := by
  apply Finite.surjective_of_injective
  intro x y h
  have h1 : y * x⁻¹ = φ (y * x⁻¹) := by
    rw [map_mul, map_inv]
    simpa [mul_assoc] using congrArg (fun t => y * t * (φ x)⁻¹) h
  exact (mul_inv_eq_one.mp (hfpf (y * x⁻¹) h1.symm)).symm

/-- **Burnside's Fixed-Point-Free Involution Theorem:**
every finite group `P` admitting a fixed-point-free automorphism `φ` with `orderOf φ = 2`
is commutative (`∀ a b : P, a * b = b * a`). -/
theorem comm_of_fpf_order_two (P : Type*) [Group P] [Finite P]
    (φ : MulAut P) (hord : orderOf φ = 2) (hfpf : ∀ g : P, φ g = g → g = 1) :
    ∀ a b : P, a * b = b * a := by
  have hpow : φ ^ 2 = 1 := hord ▸ pow_orderOf_eq_one φ
  have hφ2 : ∀ g : P, φ (φ g) = g := fun g => by
    simpa [sq] using congrArg (fun ψ : MulAut P => ψ g) hpow
  have hinv : ∀ g : P, φ g = g⁻¹ := by
    intro g
    obtain ⟨x, rfl⟩ := fpf_surjective φ hfpf g
    rw [map_mul, map_inv, hφ2, mul_inv_rev, inv_inv]
  intro a b
  have h := hinv (a⁻¹ * b⁻¹)
  rw [map_mul, hinv, hinv, mul_inv_rev, inv_inv, inv_inv] at h
  exact h

lemma outside_pow {P : Type*} [Group P] {p : ℕ} {x : P}
    (hx : x ∉ hughesSubgroup p P) : x ^ p = 1 := by
  by_contra h
  exact hx (Subgroup.subset_closure h)

lemma hughes_exp {P : Type*} [Group P] [Finite P] {p : ℕ} (hp : p.Prime)
    (hH : hughesSubgroup p P ≠ ⊤)
    (hm : ∀ a b : P, a ∉ hughesSubgroup p P → b ∈ hughesSubgroup p P →
      a ^ p = 1 → (b * a) ^ p = 1 → b ^ p = 1) :
    Monoid.exponent P = p := by
  let H := hughesSubgroup p P
  obtain ⟨a, ha⟩ : ∃ a : P, a ∉ H := by
    by_contra h
    apply hH
    apply top_unique
    intro x _
    by_contra hx
    exact h ⟨x, hx⟩
  have hd : Monoid.exponent P ∣ p := by
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro x
    by_cases hx : x ∈ H
    · have hxa : x * a ∉ H := fun h => ha (by simpa using H.mul_mem (H.inv_mem hx) h)
      exact hm a x ha hx (outside_pow ha) (outside_pow hxa)
    · exact outside_pow hx
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · have h1 := Monoid.pow_exponent_eq_one a
    rw [h, pow_one] at h1
    exact (ha (h1.symm ▸ H.one_mem)).elim
  · exact h

/-- **Unconditional Resolution of Lewis's Conjecture (`Kourovka 20.48`) for All Commutative `p`-Groups:** -/
theorem kourovka_20_48.variants.abelian
    (P : Type) [CommGroup P] [Finite P] (p : ℕ) (hp : p.Prime) (hP : IsPGroup p P)
    (hH : Subgroup.closure {g : P | g ^ p ≠ 1} ≠ ⊤) :
    Monoid.exponent P = p := by
  apply hughes_exp hp hH
  intro a b _ _ ha hba
  simpa [mul_pow, ha] using hba

/-- **Unconditional Resolution of Lewis's Conjecture (`Kourovka 20.48`) for Involution Automorphisms
(`orderOf φ = 2`) Across All Primes `p`:** -/
theorem kourovka_20_48.variants.fpf_order_two
    (P : Type) [Group P] [Finite P] (p : ℕ) (hp : p.Prime) (hP : IsPGroup p P)
    (hH : Subgroup.closure {g : P | g ^ p ≠ 1} ≠ ⊤)
    (φ : MulAut P) (hord : orderOf φ = 2) (hfpf : ∀ g : P, φ g = g → g = 1) :
    Monoid.exponent P = p := by
  letI : CommGroup P := { ‹Group P› with mul_comm := comm_of_fpf_order_two P φ hord hfpf }
  exact kourovka_20_48.variants.abelian P p hp hP hH

lemma hughes_aut_mem {P : Type*} [Group P] {p : ℕ} (φ : MulAut P) {x : P}
    (hx : x ∈ hughesSubgroup p P) : φ x ∈ hughesSubgroup p P :=
  (le_of_eq (hughesSubgroup_map_mulAut p P φ)) ⟨x, hx, rfl⟩

/-- **Unconditional Resolution of Lewis's Conjecture (`Kourovka 20.48`) for `p = 2`:**
every finite `2`-group with proper Hughes subgroup and a fixed-point-free prime-order automorphism
has exponent `2`! -/
theorem kourovka_20_48.variants.p_eq_two
    (P : Type) [Group P] [Finite P] (hP : IsPGroup 2 P)
    (hH : Subgroup.closure {g : P | g ^ 2 ≠ 1} ≠ ⊤)
    (hex : ∃ φ : MulAut P, (orderOf φ).Prime ∧ ∀ g : P, φ g = g → g = 1) :
    Monoid.exponent P = 2 := by
  obtain ⟨φ, _, hf⟩ := hex
  apply hughes_exp Nat.prime_two hH
  intro a g ha hg _ _
  let H := hughesSubgroup 2 P
  have hinv (u : P) (hu : u ∉ H) : u * g * u⁻¹ = g⁻¹ := by
    have hug : u * g ∉ H := fun h => hu (by simpa [mul_assoc] using H.mul_mem h (H.inv_mem hg))
    have h1 : u * u = 1 := by simpa [sq] using outside_pow hu
    have h2 : (u * g) * (u * g) = 1 := by simpa [sq] using outside_pow hug
    rw [inv_eq_of_mul_eq_one_right h1]
    exact eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using h2)
  obtain ⟨u, e⟩ := fpf_surjective φ hf a
  change u⁻¹ * φ u = a at e
  have hu : u ∉ H := fun h => ha (e ▸ H.mul_mem (H.inv_mem h) (hughes_aut_mem φ h))
  have hv : φ u ∉ H := fun h => hu (by simpa using hughes_aut_mem φ.symm h)
  have he : u * a = φ u := by rw [← e, mul_inv_cancel_left]
  have h : g = g⁻¹ := calc
    g = (u * g * u⁻¹)⁻¹ := by rw [hinv u hu, inv_inv]
    _ = u * (a * g * a⁻¹) * u⁻¹ := by rw [hinv a ha]; simp [mul_assoc]
    _ = (u * a) * g * (u * a)⁻¹ := by simp [mul_assoc]
    _ = g⁻¹ := by rw [he, hinv _ hv]
  exact (sq g).trans ((congrArg (g * ·) h).trans (mul_inv_cancel g))

lemma class_two_cancel {P : Type*} [Group P] {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hclass : commutator P ≤ Subgroup.center P) (x y : P)
    (hy : y ^ p = 1) (hxy : (x * y) ^ p = 1) : x ^ p = 1 := by
  let c := y * x * y⁻¹ * x⁻¹
  have hc0 : c ∈ Subgroup.center P := by
    apply hclass
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top x)
  have hc (z : P) : c * z = z * c := by
    first
    | exact (Subgroup.mem_center_iff.mp hc0 z).symm
    | exact Subgroup.mem_center_iff.mp hc0 z
  have hcp (n : ℕ) (z : P) : c ^ n * z = z * c ^ n :=
    ((show Commute c z from hc z).pow_left n).eq
  have hswap : y * x = x * y * c := by
    rw [← hc (x * y)]
    simp [c, mul_assoc]
  have moving (n : ℕ) : y ^ n * x = x * (y ^ n * c ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        y ^ (n + 1) * x = y * (y ^ n * x) := by rw [pow_succ', mul_assoc]
        _ = y * (x * (y ^ n * c ^ n)) := by rw [ih]
        _ = (x * y * c) * (y ^ n * c ^ n) := by rw [← mul_assoc y x, hswap]
        _ = x * (y ^ (n + 1) * c ^ (n + 1)) := by
          rw [mul_assoc (x * y) c, hc (y ^ n * c ^ n), pow_succ' y, pow_succ c]
          simp only [mul_assoc]
  have hcp1 : c ^ p = 1 := by
    have e := moving p
    rw [hy, one_mul, one_mul] at e
    exact mul_left_cancel (show x * c ^ p = x * 1 by rw [← e, mul_one])
  have collect (n : ℕ) : ∃ k : ℕ, 2 * k + n = n * n ∧
      (x * y) ^ n = (x ^ n * y ^ n) * c ^ k := by
    induction n with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨k, hk, he⟩ := ih
      refine ⟨n + k, by nlinarith, ?_⟩
      calc
        (x * y) ^ (n + 1) = (x ^ n * y ^ n) * (c ^ k * (x * y)) := by
          rw [pow_succ, he, mul_assoc (x ^ n * y ^ n)]
        _ = (x ^ n * y ^ n) * ((x * y) * c ^ k) := by rw [hcp k (x * y)]
        _ = x ^ n * ((y ^ n * x) * y) * c ^ k := by simp only [mul_assoc]
        _ = x ^ n * ((x * (y ^ n * c ^ n)) * y) * c ^ k := by rw [moving]
        _ = (x ^ (n + 1) * y ^ (n + 1)) * c ^ (n + k) := by
          rw [mul_assoc x (y ^ n * c ^ n) y, mul_assoc (y ^ n) (c ^ n) y,
            hcp n y, pow_succ x, pow_succ y, pow_add c]
          simp only [mul_assoc]
  obtain ⟨k, hk, he⟩ := collect p
  have ht : p ∣ 2 * k := by
    refine ⟨p - 1, ?_⟩
    rw [Nat.mul_sub, Nat.mul_one, ← hk, Nat.add_sub_cancel]
  have hn2 : ¬p ∣ 2 := by
    intro h
    exact ((Nat.dvd_prime Nat.prime_two).mp h).elim hp.ne_one hodd
  have hpk : p ∣ k := (hp.dvd_mul.mp ht).resolve_left hn2
  obtain ⟨m, hm⟩ := hpk
  have hck : c ^ k = 1 := by rw [hm, pow_mul, hcp1, one_pow]
  rw [he, hy, hck, mul_one, mul_one] at hxy
  exact hxy

/-- **Unconditional Resolution of Lewis's Conjecture (`Kourovka 20.48`) for All Odd `p`-Groups of
Nilpotency Class at Most `2` (`commutator P ≤ Subgroup.center P`):** -/
theorem kourovka_20_48.variants.odd_class_le_two
    (P : Type) [Group P] [Finite P] (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (hP : IsPGroup p P)
    (hclass : commutator P ≤ Subgroup.center P)
    (hH : Subgroup.closure {g : P | g ^ p ≠ 1} ≠ ⊤) :
    Monoid.exponent P = p := by
  apply hughes_exp hp hH
  intro a b _ _ ha hba
  exact class_two_cancel hp hodd hclass b a ha hba

set_option maxHeartbeats 800000 in
lemma characteristic_orbit {P : Type*} [Group P] [Finite P] (H : Subgroup P)
    (hstable : ∀ ψ : MulAut P, ∀ x : P, x ∈ H → ψ x ∈ H)
    (φ : MulAut P) (hq : (orderOf φ).Prime) (hfpf : ∀ g : P, φ g = g → g = 1) :
    orderOf φ ∣ Nat.card H - 1 := by
  classical
  let q := orderOf φ
  have qpos : 0 < q := hq.pos
  have comp (i j : ℕ) (z : P) :
      (φ ^ (i + j)) z = (φ ^ i) ((φ ^ j) z) := by
    rw [pow_add] <;> rfl
  have full (z : P) : (φ ^ q) z = z := by
    rw [show φ ^ q = 1 from pow_orderOf_eq_one φ] <;> rfl
  have period (x : P) (hx : x ≠ 1) (d : ℕ) (hd : 0 < d) (hlt : d < q)
      (he : (φ ^ d) x = x) : False := by
    induction d using Nat.strongRecOn with
    | _ d ih =>
      have hmul (m : ℕ) : (φ ^ (d * m)) x = x := by
        induction m with
        | zero => simp
        | succ m hm => rw [Nat.mul_succ, comp, he, hm]
      by_cases h : q % d = 0
      · have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero h
        rcases (Nat.dvd_prime hq).mp hdq with h1 | h1
        · rw [h1, pow_one] at he
          exact hx (hfpf x he)
        · exact (ne_of_lt hlt) h1
      · have hr := Nat.mod_lt q hd
        apply ih (q % d) hr (Nat.pos_of_ne_zero h) (lt_trans hr hlt)
        calc
          (φ ^ (q % d)) x = (φ ^ (q % d)) ((φ ^ (d * (q / d))) x) := by
            rw [hmul]
          _ = x := by rw [← comp, Nat.mod_add_div, full]
  have separate (x : P) (hx : x ≠ 1) (i j : ℕ) (hij : i < j) (hj : j < q)
      (he : (φ ^ i) x = (φ ^ j) x) : False := by
    apply period x hx (j - i) (Nat.sub_pos_of_lt hij)
      (lt_of_le_of_lt (Nat.sub_le j i) hj)
    apply (φ ^ i).injective
    rw [← comp, Nat.add_sub_of_le hij.le]
    exact he.symm
  have count (n : ℕ) (s : Finset P) (hn : s.card = n)
      (hne : (1 : P) ∉ s) (hs : ∀ y ∈ s, φ y ∈ s) : q ∣ n := by
    induction n using Nat.strongRecOn generalizing s with
    | _ n ih =>
      subst n
      by_cases hempty : s = ∅
      · simp [hempty]
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hx1 : x ≠ 1 := fun e => hne (e ▸ hx)
      let o : Finset P := (Finset.range q).image (fun i : ℕ => (φ ^ i) x)
      have hoc : o.card = q := by
        calc
          o.card = (Finset.range q).card := by
            unfold o
            apply Finset.card_image_of_injOn
            intro i hi j hj he
            rcases lt_trichotomy i j with hij | hij | hij
            · exact (separate x hx1 i j hij (Finset.mem_range.mp hj) he).elim
            · exact hij
            · exact (separate x hx1 j i hij (Finset.mem_range.mp hi) he.symm).elim
          _ = q := Finset.card_range q
      have hsx (i : ℕ) : (φ ^ i) x ∈ s := by
        induction i with
        | zero => simpa using hx
        | succ i hi =>
          rw [pow_succ']
          exact hs _ hi
      have hsub : o ⊆ s := by
        intro z hz
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
        exact hsx i
      have hback (y : P) (hy : φ y ∈ o) : y ∈ o := by
        obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hy
        have hi' := Finset.mem_range.mp hi
        change (φ ^ i) x = φ y at he
        cases i with
        | zero =>
          refine Finset.mem_image.mpr
            ⟨q - 1, Finset.mem_range.mpr (Nat.sub_lt qpos Nat.one_pos), ?_⟩
          change (φ ^ (q - 1)) x = y
          apply φ.injective
          have he' : x = φ y := by simpa using he
          change (φ * φ ^ (q - 1)) x = φ y
          rw [← pow_succ', Nat.sub_add_cancel qpos, full, he']
        | succ i =>
          refine Finset.mem_image.mpr
            ⟨i, Finset.mem_range.mpr (lt_trans (Nat.lt_succ_self i) hi'), ?_⟩
          rw [pow_succ'] at he
          exact φ.injective he
      have hle : q ≤ s.card := by
        rw [← hoc]
        exact Finset.card_le_card hsub
      have hdif : (s \ o).card = s.card - q := by
        rw [Finset.card_sdiff_of_subset hsub, hoc]
      have hlt : (s \ o).card < s.card := by
        rw [hdif]
        exact Nat.sub_lt (lt_of_lt_of_le qpos hle) qpos
      have hd : q ∣ (s \ o).card := by
        apply ih _ hlt (s \ o) rfl
        · intro h
          exact hne (Finset.mem_sdiff.mp h).1
        · intro y hy
          obtain ⟨hys, hyo⟩ := Finset.mem_sdiff.mp hy
          exact Finset.mem_sdiff.mpr ⟨hs y hys, fun h => hyo (hback y h)⟩
      have hadd := dvd_add hd (dvd_refl q)
      rwa [hdif, Nat.sub_add_cancel hle] at hadd
  letI := Fintype.ofFinite H
  let S : Finset P := Finset.univ.image (fun x : H => (x : P))
  have hS (x : P) : x ∈ S ↔ x ∈ H := by
    constructor
    · intro hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact y.property
    · intro hx
      exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩
  have hcard : S.card = Nat.card H := by
    calc
      S.card = (Finset.univ : Finset H).card := by
        unfold S
        apply Finset.card_image_of_injective
        intro a b e
        exact Subtype.ext e
      _ = Nat.card H := by rw [Finset.card_univ, Nat.card_eq_fintype_card]
  have h1 : (1 : P) ∈ S := (hS 1).mpr H.one_mem
  have herase : (S.erase 1).card = Nat.card H - 1 := by
    rw [Finset.card_erase_of_mem h1, hcard]
  rw [← herase]
  apply count _ (S.erase 1) rfl
  · simp
  · intro x hx
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
    apply Finset.mem_erase.mpr
    refine ⟨?_, (hS (φ x)).mpr (hstable φ x ((hS x).mp hmem))⟩
    intro he
    exact hne (φ.injective (he.trans (map_one φ).symm))

/-- **Fixed-Point-Free Orbit Congruence (`orderOf φ ∣ |P| - 1` and `orderOf φ ∣ |H_p(P)| - 1`):**
for every finite group `P` and every fixed-point-free automorphism `φ : MulAut P` of prime order `q`,
`q` divides both `Nat.card P - 1` and `Nat.card (hughesSubgroup p P) - 1`. -/
theorem orderOf_dvd_card_sub_one_and_hughes
    (P : Type*) [Group P] [Finite P] (p : ℕ) (φ : MulAut P)
    (hq : (orderOf φ).Prime) (hfpf : ∀ g : P, φ g = g → g = 1) :
    orderOf φ ∣ Nat.card P - 1 ∧ orderOf φ ∣ Nat.card (hughesSubgroup p P) - 1 := by
  constructor
  · have h := characteristic_orbit (⊤ : Subgroup P) (fun _ _ _ => Subgroup.mem_top _) φ hq hfpf
    let e : (⊤ : Subgroup P) ≃ P :=
      ⟨Subtype.val, fun x => ⟨x, Subgroup.mem_top x⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Nat.card_congr e] at h
    exact h
  · exact characteristic_orbit (hughesSubgroup p P) (fun ψ _ hx => hughes_aut_mem ψ hx) φ hq hfpf

end Kourovka.«20.48»
