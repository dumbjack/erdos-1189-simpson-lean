/-
Copyright 2026 Hong Haomiao (洪浩淼) & Gemini Neon.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Simpson's Theorem (1985) on Irreducible Covering Sets (Erdős Problem #1189)

Lean 4 formalization by **Gemini Neon** of `Erdos1189.erdos_1189.variants.simpson` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/1189.lean`).

*Reference:* R. J. Simpson, *Regular coverings of the integers by arithmetic progressions*,
Acta Arith. **45** (1985), 145–152; P. Balister, B. Bollobás, R. Morris, J. Sahasrabudhe,
M. Tiba, *The structure and number of Erdős covering systems*, J. Eur. Math. Soc. **26**
(2024), 75–109, Theorem 2.4.
-/

@[expose] public section

namespace Erdos1189

/-- `M` is a covering set: all its elements are $> 1$ and some choice of residues
`a m (mod m)`, one for each `m ∈ M`, is such that every integer satisfies at least one of the
congruences. -/
def IsCoveringSet (M : Finset ℕ) : Prop :=
  (∀ m ∈ M, 1 < m) ∧ ∃ a : ℕ → ℤ, ∀ z : ℤ, ∃ m ∈ M, z ≡ a m [ZMOD m]

/-- `M` is an irreducible covering set: it is a covering set and no proper subset of it is. -/
def IsIrreducibleCoveringSet (M : Finset ℕ) : Prop :=
  IsCoveringSet M ∧ ∀ N : Finset ℕ, N ⊂ M → ¬ IsCoveringSet N

section Proof

/-- The Simpson weight of a positive integer: $\sum_{p \mid n} v_p(n) (p - 1)$. -/
private def simpsonWeight (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p * (p - 1)

private lemma simpsonWeight_one : simpsonWeight 1 = 0 := by
  simp [simpsonWeight]

private lemma simpsonWeight_mul_prime {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    simpsonWeight (p * m) = (p - 1) + simpsonWeight m := by
  unfold simpsonWeight
  have hpm : p * m ≠ 0 := mul_ne_zero hp.ne_zero (Nat.ne_of_gt hm)
  have hfac : (p * m).factorization = p.factorization + m.factorization :=
    Nat.factorization_mul hp.ne_zero (Nat.ne_of_gt hm)
  have hpf : (p * m).primeFactors = insert p m.primeFactors := by
    rw [Nat.primeFactors_mul hp.ne_zero (Nat.ne_of_gt hm), hp.primeFactors]
    simp
  rw [hpf, hfac]
  by_cases hmem : p ∈ m.primeFactors
  · rw [Finset.insert_eq_of_mem hmem]
    have hsplit : ∑ q ∈ m.primeFactors, (p.factorization + m.factorization) q * (q - 1) =
        ∑ q ∈ m.primeFactors, (p.factorization q * (q - 1) + m.factorization q * (q - 1)) := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finsupp.add_apply, add_mul]
    rw [hsplit, Finset.sum_add_distrib]
    have hp_sum : ∑ q ∈ m.primeFactors, p.factorization q * (q - 1) = p - 1 := by
      rw [Finset.sum_eq_single p]
      · simp [hp.factorization_self]
      · intro q _ hqp
        rw [hp.factorization, Finsupp.single_eq_of_ne hqp, zero_mul]
      · intro hnot; exact absurd hmem hnot
    rw [hp_sum]
  · rw [Finset.sum_insert hmem]
    have hm_zero : m.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hmem
    have hfirst : (p.factorization + m.factorization) p * (p - 1) = p - 1 := by
      rw [Finsupp.add_apply, hp.factorization_self, hm_zero]
      omega
    rw [hfirst]
    congr 1
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqp : q ≠ p := fun h ↦ hmem (h ▸ hq)
    rw [Finsupp.add_apply, hp.factorization, Finsupp.single_eq_of_ne hqp, zero_add]

private lemma nat_le_two_pow_sub_one (p : ℕ) (hp : 1 ≤ p) : p ≤ 2 ^ (p - 1) := by
  induction p with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ m =>
      have hm : m + 1 ≤ 2 ^ m := ih (by omega)
      simp only [Nat.add_sub_cancel]
      rw [pow_succ]
      omega

private lemma le_two_pow_simpsonWeight (n : ℕ) (hn : 0 < n) : n ≤ 2 ^ simpsonWeight n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn1
    · simp [simpsonWeight_one]
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hdvd : p ∣ n := Nat.minFac_dvd n
      obtain ⟨m, hm_eq⟩ := hdvd
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | h
        · rw [mul_zero] at hm_eq; omega
        · exact h
      have hm_lt : m < n := by
        have hp2 : 2 ≤ p := hp.two_le
        rw [hm_eq]; nlinarith
      have ihm : m ≤ 2 ^ simpsonWeight m := ih m hm_lt hm_pos
      have hp_le : p ≤ 2 ^ (p - 1) := nat_le_two_pow_sub_one p (by have := hp.two_le; omega)
      rw [hm_eq, simpsonWeight_mul_prime hp hm_pos, pow_add]
      exact Nat.mul_le_mul hp_le ihm

/-- Simpson's lower bound on the cardinality of a finite family of congruence classes covering
`ℤ` that contains an essential class `(m₀, a₀)` (witnessed by an integer `x₀` covered by no
other class in `S`): `1 + simpsonWeight m₀ ≤ S.card`. -/
private lemma simpson_card_bound :
    ∀ m₀ : ℕ, 0 < m₀ →
      ∀ (S : Finset (ℕ × ℤ)) (a₀ x₀ : ℤ),
        (∀ c ∈ S, 0 < c.1) →
        (∀ z : ℤ, ∃ c ∈ S, z ≡ c.2 [ZMOD (c.1 : ℤ)]) →
        (m₀, a₀) ∈ S →
        x₀ ≡ a₀ [ZMOD (m₀ : ℤ)] →
        (∀ c ∈ S, c ≠ (m₀, a₀) → ¬ (x₀ ≡ c.2 [ZMOD (c.1 : ℤ)])) →
        1 + simpsonWeight m₀ ≤ S.card := by
  intro m₀
  induction m₀ using Nat.strong_induction_on with
  | ind m₀ ih =>
    intro hm₀ S a₀ x₀ hpos hcov hmem hx₀ huniq
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm₀) with rfl | hm₀_gt
    · rw [simpsonWeight_one]
      exact Finset.card_pos.mpr ⟨(1, a₀), hmem⟩
    · set p := m₀.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_pos : 0 < p := hp.pos
      have hp_posZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
      have hdvd_m₀ : p ∣ m₀ := Nat.minFac_dvd m₀
      obtain ⟨m₀', hm₀_eq⟩ := hdvd_m₀
      have hm₀'_pos : 0 < m₀' := by
        rcases Nat.eq_zero_or_pos m₀' with rfl | h
        · rw [mul_zero] at hm₀_eq; omega
        · exact h
      have hm₀'_lt : m₀' < m₀ := by
        have hp2 : 2 ≤ p := hp.two_le
        rw [hm₀_eq]; nlinarith
      -- Partition `S` into classes with `p ∤ m` (`S_cop`) and classes with `p ∣ m` grouped by `a % p`
      let S_cop : Finset (ℕ × ℤ) := S.filter fun c ↦ ¬ (p ∣ c.1)
      let S_div : Finset (ℕ × ℤ) := S.filter fun c ↦ p ∣ c.1
      let resModP (a : ℤ) : ℕ := (a % (p : ℤ)).toNat
      have hres_lt : ∀ a : ℤ, resModP a < p := by
        intro a
        have h1 : 0 ≤ a % (p : ℤ) := Int.emod_nonneg a (ne_of_gt hp_posZ)
        have h2 : a % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos a hp_posZ
        dsimp [resModP]; omega
      have hres_mod : ∀ a : ℤ, (resModP a : ℤ) ≡ a [ZMOD (p : ℤ)] := by
        intro a
        have h1 : 0 ≤ a % (p : ℤ) := Int.emod_nonneg a (ne_of_gt hp_posZ)
        have hcoe : (resModP a : ℤ) = a % (p : ℤ) := Int.toNat_of_nonneg h1
        rw [hcoe]
        exact Int.mod_modEq a (p : ℤ)
      let S_r (r : ℕ) : Finset (ℕ × ℤ) := S_div.filter fun c ↦ resModP c.2 = r
      let r₀ : ℕ := resModP a₀
      have hr₀_mem : r₀ ∈ Finset.range p := Finset.mem_range.mpr (hres_lt a₀)
      -- Disjointness & cardinality partition: `S.card = S_cop.card + ∑ r ∈ range p, (S_r r).card`
      have hcard_part : S.card = S_cop.card + ∑ r ∈ Finset.range p, (S_r r).card := by
        have h1 : S.card = S_cop.card + S_div.card := by
          have := Finset.card_filter_add_card_filter_not (s := S) (fun c : ℕ × ℤ ↦ p ∣ c.1)
          dsimp [S_cop, S_div]; omega
        have h2 : S_div.card = ∑ r ∈ Finset.range p, (S_r r).card := by
          have hmaps : ∀ c ∈ S_div, resModP c.2 ∈ Finset.range p :=
            fun c _ ↦ Finset.mem_range.mpr (hres_lt c.2)
          exact Finset.card_eq_sum_card_fiberwise hmaps
        omega
      -- Step 1: Every `r ∈ (range p).erase r₀` has `(S_r r).Nonempty` by CRT!
      have hSr_nonempty : ∀ r ∈ (Finset.range p).erase r₀, (S_r r).Nonempty := by
        intro r hr
        have hr_ne : r ≠ r₀ := Finset.ne_of_mem_erase hr
        have hr_lt : r < p := Finset.mem_range.mp (Finset.mem_of_mem_erase hr)
        -- Product of all moduli in `S_cop` is positive and coprime to `p`
        let M₁ : ℕ := ∏ c ∈ S_cop, c.1
        have hM₁_cop : Nat.Coprime M₁ p :=
          Nat.Coprime.prod_left fun c hc ↦
            (hp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hc).2).symm
        -- Bézout combination gives `y ≡ x₀ [ZMOD M₁]` and `y ≡ r [ZMOD p]`
        have hbez : (M₁ : ℤ) * Nat.gcdA M₁ p + (p : ℤ) * Nat.gcdB M₁ p = 1 := by
          have := Nat.gcd_eq_gcd_ab M₁ p
          rw [hM₁_cop.gcd_eq_one] at this
          push_cast at this; linarith
        let y : ℤ := x₀ * ((p : ℤ) * Nat.gcdB M₁ p) + (r : ℤ) * ((M₁ : ℤ) * Nat.gcdA M₁ p)
        have hy_mod_M₁ : y ≡ x₀ [ZMOD (M₁ : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          have : x₀ - y = (M₁ : ℤ) * ((x₀ - (r : ℤ)) * Nat.gcdA M₁ p) := by
            have h1 : (p : ℤ) * Nat.gcdB M₁ p = 1 - (M₁ : ℤ) * Nat.gcdA M₁ p := by linarith
            dsimp [y]; rw [h1]; ring
          exact ⟨(x₀ - (r : ℤ)) * Nat.gcdA M₁ p, this⟩
        have hy_mod_p : y ≡ (r : ℤ) [ZMOD (p : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          have : (r : ℤ) - y = (p : ℤ) * (((r : ℤ) - x₀) * Nat.gcdB M₁ p) := by
            have h1 : (M₁ : ℤ) * Nat.gcdA M₁ p = 1 - (p : ℤ) * Nat.gcdB M₁ p := by linarith
            dsimp [y]; rw [h1]; ring
          exact ⟨((r : ℤ) - x₀) * Nat.gcdB M₁ p, this⟩
        obtain ⟨c, hcS, hyc⟩ := hcov y
        by_cases hpc : p ∣ c.1
        · refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hcS, hpc⟩, ?_⟩⟩
          have hyc_p : y ≡ c.2 [ZMOD (p : ℤ)] := hyc.of_dvd (by exact_mod_cast hpc)
          have hrc : (r : ℤ) ≡ c.2 [ZMOD (p : ℤ)] := hy_mod_p.symm.trans hyc_p
          have hres_eq : (r : ℤ) % (p : ℤ) = c.2 % (p : ℤ) := hrc
          have hmod_r : (r : ℤ) % (p : ℤ) = (r : ℤ) :=
            Int.emod_eq_of_lt (Int.natCast_nonneg r) (by exact_mod_cast hr_lt)
          dsimp [resModP]
          rw [← hres_eq, hmod_r, Int.toNat_natCast]
        · exfalso
          have hc_cop : c ∈ S_cop := Finset.mem_filter.mpr ⟨hcS, hpc⟩
          have hdvd_M₁ : c.1 ∣ M₁ := Finset.dvd_prod_of_mem (fun x : ℕ × ℤ ↦ x.1) hc_cop
          have hyx₀_c : x₀ ≡ y [ZMOD (c.1 : ℤ)] :=
            (hy_mod_M₁.symm).of_dvd (by exact_mod_cast hdvd_M₁)
          have hx₀_c : x₀ ≡ c.2 [ZMOD (c.1 : ℤ)] := hyx₀_c.trans hyc
          have hc_ne : c ≠ (m₀, a₀) := by
            intro heq
            rw [heq] at hpc
            exact hpc ⟨m₀', hm₀_eq⟩
          exact huniq c hcS hc_ne hx₀_c
      -- Step 2: Restrict to the residue class `r₀ + p * t` and apply induction hypothesis to `m₀'`
      -- First map `S_cop` to classes in `t`: for `c = (m, a) ∈ S_cop`, `r₀ + p * t ≡ a [ZMOD m]`
      -- is equivalent to `t ≡ (a - r₀) * inv_p(m) [ZMOD m]`.
      let liftCop (c : ℕ × ℤ) : ℕ × ℤ :=
        (c.1, (c.2 - (r₀ : ℤ)) * Nat.gcdA p c.1)
      let liftDiv (c : ℕ × ℤ) : ℕ × ℤ :=
        (c.1 / p, (c.2 - (r₀ : ℤ)) / (p : ℤ))
      let S' : Finset (ℕ × ℤ) := S_cop.image liftCop ∪ (S_r r₀).image liftDiv
      have hS'_card : S'.card ≤ S_cop.card + (S_r r₀).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
      -- Equivalence lemmas for `liftCop` and `liftDiv`
      have hcop_iff : ∀ c ∈ S_cop, ∀ t : ℤ,
          t ≡ (liftCop c).2 [ZMOD ((liftCop c).1 : ℤ)] ↔
            (r₀ : ℤ) + (p : ℤ) * t ≡ c.2 [ZMOD (c.1 : ℤ)] := by
        intro c hc t
        have hndvd : ¬ (p ∣ c.1) := (Finset.mem_filter.mp hc).2
        have hcop : Nat.Coprime p c.1 := hp.coprime_iff_not_dvd.mpr hndvd
        have hbez : (p : ℤ) * Nat.gcdA p c.1 + (c.1 : ℤ) * Nat.gcdB p c.1 = 1 := by
          have := Nat.gcd_eq_gcd_ab p c.1
          rw [hcop.gcd_eq_one] at this; push_cast at this; linarith
        have hpa : (p : ℤ) * Nat.gcdA p c.1 ≡ 1 [ZMOD (c.1 : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          exact ⟨Nat.gcdB p c.1, by linarith⟩
        dsimp [liftCop]
        constructor
        · intro ht
          have h1 : (p : ℤ) * t ≡ (p : ℤ) * ((c.2 - (r₀ : ℤ)) * Nat.gcdA p c.1) [ZMOD (c.1 : ℤ)] :=
            ht.mul_left (p : ℤ)
          have h2 : (p : ℤ) * ((c.2 - (r₀ : ℤ)) * Nat.gcdA p c.1) ≡ c.2 - (r₀ : ℤ) [ZMOD (c.1 : ℤ)] := by
            have : (p : ℤ) * ((c.2 - (r₀ : ℤ)) * Nat.gcdA p c.1) =
                (c.2 - (r₀ : ℤ)) * ((p : ℤ) * Nat.gcdA p c.1) := by ring
            rw [this]
            simpa using hpa.mul_left (c.2 - (r₀ : ℤ))
          have h3 : (r₀ : ℤ) + (p : ℤ) * t ≡ (r₀ : ℤ) + (c.2 - (r₀ : ℤ)) [ZMOD (c.1 : ℤ)] :=
            (h1.trans h2).add_left (r₀ : ℤ)
          simpa using h3
        · intro hrt
          have h1 : (p : ℤ) * t ≡ c.2 - (r₀ : ℤ) [ZMOD (c.1 : ℤ)] := by
            have := hrt.sub_left (r₀ : ℤ)
            have h1' : (r₀ : ℤ) - ((r₀ : ℤ) + (p : ℤ) * t) = -((p : ℤ) * t) := by ring
            have h2' : (r₀ : ℤ) - c.2 = -(c.2 - (r₀ : ℤ)) := by ring
            rw [h1', h2'] at this
            simpa using this.neg
          have h2 := h1.mul_right (Nat.gcdA p c.1)
          have h3 : ((p : ℤ) * t) * Nat.gcdA p c.1 ≡ t [ZMOD (c.1 : ℤ)] := by
            have : ((p : ℤ) * t) * Nat.gcdA p c.1 = t * ((p : ℤ) * Nat.gcdA p c.1) := by ring
            rw [this]
            simpa using hpa.mul_left t
          exact h3.symm.trans h2
      have hdiv_iff : ∀ c ∈ S_r r₀, ∀ t : ℤ,
          t ≡ (liftDiv c).2 [ZMOD ((liftDiv c).1 : ℤ)] ↔
            (r₀ : ℤ) + (p : ℤ) * t ≡ c.2 [ZMOD (c.1 : ℤ)] := by
        intro c hc t
        have hc_div : p ∣ c.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
        have hc_res : resModP c.2 = r₀ := (Finset.mem_filter.mp hc).2
        have hpdvd_a : (p : ℤ) ∣ c.2 - (r₀ : ℤ) := by
          have h := hres_mod c.2
          rw [hc_res] at h
          exact Int.modEq_iff_dvd.mp h
        have ha_eq : c.2 = (r₀ : ℤ) + (p : ℤ) * ((c.2 - (r₀ : ℤ)) / (p : ℤ)) := by
          have := Int.mul_ediv_cancel' hpdvd_a
          linarith
        have hm_eq : (c.1 : ℤ) = (p : ℤ) * ((c.1 / p : ℕ) : ℤ) := by
          exact_mod_cast (Nat.mul_div_cancel' hc_div).symm
        dsimp [liftDiv]
        rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
        constructor
        · rintro ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have hsub : c.2 - ((r₀ : ℤ) + (p : ℤ) * t) = (p : ℤ) * ((c.2 - (r₀ : ℤ)) / (p : ℤ) - t) := by
            conv_lhs => rw [ha_eq]
            ring
          rw [hsub, hk, hm_eq, Int.mul_ediv_cancel_left _ (ne_of_gt hp_posZ)]; ring
        · rintro ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have hsub : c.2 - ((r₀ : ℤ) + (p : ℤ) * t) = (p : ℤ) * ((c.2 - (r₀ : ℤ)) / (p : ℤ) - t) := by
            conv_lhs => rw [ha_eq]
            ring
          rw [hsub, hm_eq] at hk
          have hne : (p : ℤ) ≠ 0 := ne_of_gt hp_posZ
          have : (p : ℤ) * ((c.2 - (r₀ : ℤ)) / (p : ℤ) - t) = (p : ℤ) * (((c.1 / p : ℕ) : ℤ) * k) := by
            linarith
          exact mul_left_cancel₀ hne this
      -- Check all hypotheses of the IH for `S'` and `liftDiv (m₀, a₀)`
      have hm₀a₀_Sr : (m₀, a₀) ∈ S_r r₀ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmem, ⟨m₀', hm₀_eq⟩⟩, rfl⟩
      let a₀' : ℤ := (a₀ - (r₀ : ℤ)) / (p : ℤ)
      have hlift_m₀ : liftDiv (m₀, a₀) = (m₀', a₀') := by
        dsimp [liftDiv, a₀']
        rw [hm₀_eq, Nat.mul_div_cancel_left m₀' hp_pos]
      have hmem' : (m₀', a₀') ∈ S' := by
        rw [← hlift_m₀]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm₀a₀_Sr)
      have hpos' : ∀ c' ∈ S', 0 < c'.1 := by
        intro c' hc'
        rcases Finset.mem_union.mp hc' with h1 | h2
        · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h1
          exact hpos c (Finset.mem_filter.mp hc).1
        · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h2
          have hcS : c ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1
          have hpc : p ∣ c.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
          have hcpos : 0 < c.1 := hpos c hcS
          exact Nat.div_pos (Nat.le_of_dvd hcpos hpc) hp_pos
      have hcov' : ∀ t : ℤ, ∃ c' ∈ S', t ≡ c'.2 [ZMOD (c'.1 : ℤ)] := by
        intro t
        obtain ⟨c, hcS, htc⟩ := hcov ((r₀ : ℤ) + (p : ℤ) * t)
        by_cases hpc : p ∣ c.1
        · have htc_p : (r₀ : ℤ) + (p : ℤ) * t ≡ c.2 [ZMOD (p : ℤ)] :=
            htc.of_dvd (by exact_mod_cast hpc)
          have hr₀_c : (r₀ : ℤ) ≡ c.2 [ZMOD (p : ℤ)] := by
            have h1 : (r₀ : ℤ) ≡ (r₀ : ℤ) + (p : ℤ) * t [ZMOD (p : ℤ)] := by
              rw [Int.modEq_iff_dvd]; exact ⟨t, by ring⟩
            exact h1.trans htc_p
          have hc_res : resModP c.2 = r₀ := by
            have hmod : (r₀ : ℤ) % (p : ℤ) = c.2 % (p : ℤ) := hr₀_c
            have hr₀_lt := hres_lt a₀
            have hmod_r₀ : (r₀ : ℤ) % (p : ℤ) = (r₀ : ℤ) :=
              Int.emod_eq_of_lt (Int.natCast_nonneg r₀) (by exact_mod_cast hr₀_lt)
            dsimp [resModP]
            rw [← hmod, hmod_r₀, Int.toNat_natCast]
          have hc_Sr : c ∈ S_r r₀ :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hcS, hpc⟩, hc_res⟩
          exact ⟨liftDiv c, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc_Sr),
            (hdiv_iff c hc_Sr t).mpr htc⟩
        · have hc_cop : c ∈ S_cop := Finset.mem_filter.mpr ⟨hcS, hpc⟩
          exact ⟨liftCop c, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc_cop),
            (hcop_iff c hc_cop t).mpr htc⟩
      -- Witness `t₀ = (x₀ - r₀) / p`
      have hx₀_mod_p : (r₀ : ℤ) ≡ x₀ [ZMOD (p : ℤ)] :=
        (hres_mod a₀).trans (hx₀.symm.of_dvd (by exact_mod_cast (⟨m₀', hm₀_eq⟩ : p ∣ m₀)))
      let t₀ : ℤ := (x₀ - (r₀ : ℤ)) / (p : ℤ)
      have hx₀_eq : (r₀ : ℤ) + (p : ℤ) * t₀ = x₀ := by
        have hdvd := Int.modEq_iff_dvd.mp hx₀_mod_p
        have := Int.mul_ediv_cancel' hdvd
        dsimp [t₀]; linarith
      have ht₀_mod : t₀ ≡ a₀' [ZMOD (m₀' : ℤ)] := by
        have h := (hdiv_iff (m₀, a₀) hm₀a₀_Sr t₀).mpr (by rw [hx₀_eq]; exact hx₀)
        rw [hlift_m₀] at h
        exact h
      have huniq' : ∀ c' ∈ S', c' ≠ (m₀', a₀') → ¬ (t₀ ≡ c'.2 [ZMOD (c'.1 : ℤ)]) := by
        intro c' hc' hne hmod
        rcases Finset.mem_union.mp hc' with h1 | h2
        · obtain ⟨c, hc_cop, rfl⟩ := Finset.mem_image.mp h1
          have hx₀_c : x₀ ≡ c.2 [ZMOD (c.1 : ℤ)] := by
            rw [← hx₀_eq]; exact (hcop_iff c hc_cop t₀).mp hmod
          have hc_ne : c ≠ (m₀, a₀) := by
            intro heq
            exact (Finset.mem_filter.mp hc_cop).2 (heq ▸ ⟨m₀', hm₀_eq⟩)
          exact huniq c (Finset.mem_filter.mp hc_cop).1 hc_ne hx₀_c
        · obtain ⟨c, hc_Sr, rfl⟩ := Finset.mem_image.mp h2
          have hx₀_c : x₀ ≡ c.2 [ZMOD (c.1 : ℤ)] := by
            rw [← hx₀_eq]; exact (hdiv_iff c hc_Sr t₀).mp hmod
          have hc_ne : c ≠ (m₀, a₀) := by
            intro heq
            exact hne (heq ▸ hlift_m₀)
          exact huniq c (Finset.mem_filter.mp (Finset.mem_filter.mp hc_Sr).1).1 hc_ne hx₀_c
      -- Apply IH to `m₀'`!
      have hIH : 1 + simpsonWeight m₀' ≤ S'.card :=
        ih m₀' hm₀'_lt hm₀'_pos S' a₀' t₀ hpos' hcov' hmem' ht₀_mod huniq'
      -- Combine with `∑ r ∈ (range p).erase r₀, (S_r r).card ≥ p - 1`
      have hother : p - 1 ≤ ∑ r ∈ (Finset.range p).erase r₀, (S_r r).card := by
        have h1 : ∀ r ∈ (Finset.range p).erase r₀, 1 ≤ (S_r r).card :=
          fun r hr ↦ Finset.card_pos.mpr (hSr_nonempty r hr)
        have h2 := Finset.sum_le_sum h1
        simp only [Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_erase_of_mem hr₀_mem, Finset.card_range] at h2
        exact h2
      have hsum_split : ∑ r ∈ Finset.range p, (S_r r).card =
          (S_r r₀).card + ∑ r ∈ (Finset.range p).erase r₀, (S_r r).card :=
        (Finset.add_sum_erase (Finset.range p) (fun r ↦ (S_r r).card) hr₀_mem).symm
      rw [hm₀_eq, simpsonWeight_mul_prime hp hm₀'_pos]
      omega

end Proof

/--
Simpson [Si85] proved $n_k \leq 2^{k-1}$.

Here $n_k$ is the largest element of an irreducible covering set of size $k$. The bound follows
from Simpson's theorem [Si85] (see [BBMST24, Theorem 2.4]), as stated in [BBMST24, Section 1].
-/
theorem erdos_1189.variants.simpson (M : Finset ℕ) (hM : IsIrreducibleCoveringSet M) :
    ∀ n ∈ M, n ≤ 2 ^ (M.card - 1) := by
  intro n hn
  obtain ⟨⟨hgt1, a, ha⟩, hirr⟩ := hM
  -- Removing `n` leaves a proper subset of `M`, which cannot be a covering set
  have hsub : M.erase n ⊂ M := Finset.erase_ssubset hn
  have hnot : ¬ IsCoveringSet (M.erase n) := hirr (M.erase n) hsub
  have hnot_cov : ¬ ∀ z : ℤ, ∃ m ∈ M.erase n, z ≡ a m [ZMOD m] := by
    intro hcov
    exact hnot ⟨fun m hm ↦ hgt1 m (Finset.mem_of_mem_erase hm), a, hcov⟩
  push Not at hnot_cov
  obtain ⟨x₀, hx₀_not⟩ := hnot_cov
  -- Since `M` covers `x₀` and `M.erase n` does not, `n` must cover `x₀`
  obtain ⟨m_cov, hm_cov, hxm⟩ := ha x₀
  have hm_eq : m_cov = n := by
    by_contra hne
    exact hx₀_not m_cov (Finset.mem_erase.mpr ⟨hne, hm_cov⟩) hxm
  rw [hm_eq] at hxm
  -- Build the family `S = M.image (fun m ↦ (m, a m))` of cardinality `M.card`
  let S : Finset (ℕ × ℤ) := M.image fun m ↦ (m, a m)
  have hS_card : S.card = M.card :=
    Finset.card_image_of_injective M (fun _ _ h ↦ (Prod.mk.inj h).1)
  have hn_pos : 0 < n := by have := hgt1 n hn; omega
  have hbound : 1 + simpsonWeight n ≤ S.card := by
    refine simpson_card_bound n hn_pos S (a n) x₀ ?_ ?_ ?_ hxm ?_
    · intro c hc
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hc
      have := hgt1 m hm; omega
    · intro z
      obtain ⟨m, hm, hzm⟩ := ha z
      exact ⟨(m, a m), Finset.mem_image_of_mem _ hm, hzm⟩
    · exact Finset.mem_image_of_mem _ hn
    · intro c hc hne
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hc
      have hmn : m ≠ n := fun h ↦ hne (by subst h; rfl)
      exact hx₀_not m (Finset.mem_erase.mpr ⟨hmn, hm⟩)
  rw [hS_card] at hbound
  have hle_pow : n ≤ 2 ^ simpsonWeight n := le_two_pow_simpsonWeight n hn_pos
  have hmono : 2 ^ simpsonWeight n ≤ 2 ^ (M.card - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  exact hle_pow.trans hmono

end Erdos1189
