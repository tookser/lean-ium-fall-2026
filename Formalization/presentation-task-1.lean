import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Group.Int.Units
import Mathlib.RingTheory.Polynomial.GaussLemma

open Polynomial Finset

/-
Основные теоремы - irreducible_polynom1 и irreducible_polynom2.
Для различности только первых n значений есть две вспомогательные с "_of_injOn".
При доказательстве значительно использовался чатбот (chatgpt 6.3 Astra в режиме High effort).

Встретившиеся проблемы:
- Наибольшая сложность - с обнаружением нужных лемм в Matlib
- Непривычно читать много кода
- Неудобство импорта (перезагрузка файла не всегда срабатывала корректно)
- Импорт папок отсутствует; весь матлиб импортировать тяжело вычислительно
- (n: ℕ), использованный после использования - добавляет крестик (shadowing) к прошлой переменной,
  - example (polynomial n r: ...) (n : ℕ) (h : 1 ≤ n) : True := by
- склонность чатбота к использованию менее знакомых мне тактик (в большей части убирается просьбой так не делать)
  - например (эти используются)
  - termination_by - тактика для рекурсивных доказательств
  - decreasing_by -//-
-/

noncomputable def prodLinear (r : ℕ → ℤ) (n : ℕ) : ℤ[X] :=
  ∏ i ∈ range n, (X - C (r i))

noncomputable def polynom1 (r : ℕ → ℤ) (n : ℕ) : ℤ[X] :=
  prodLinear r n - 1

noncomputable def polynom2 (r : ℕ → ℤ) (n : ℕ) : ℤ[X] :=
  (∏ i ∈ range n, (X - C (r i)) ^ 2) + 1

variable (r : ℕ → ℤ) (n : ℕ)

-- произведение квадратов равно квадрату произведения.
lemma polynom2_eq : polynom2 r n = (prodLinear r n) ^ 2 + 1 := by
  rw [polynom2, Finset.prod_pow, prodLinear]

-- унитарность x-c
lemma monic_prod_linear : (prodLinear r n).Monic := by
  apply monic_prod_of_monic
  intro i _
  exact monic_X_sub_C (r i)

-- у произведения линейных полиномов natDegree = количеству полиномов
lemma degree_prod_linear : (prodLinear r n).natDegree = n := by
  rw [prodLinear, natDegree_prod_of_monic]
  · simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]
  · intro i _
    exact monic_X_sub_C (r i)

-- у eval_prod_linear в точках-значениях функции - функция равняется 0
lemma eval_prod_linear {i : ℕ} (hi : i < n) :
    (prodLinear r n).eval (r i) = 0 := by
  rw [prodLinear, eval_prod]
  apply prod_eq_zero (mem_range.mpr hi)
  rw [eval_sub, eval_X, eval_C, sub_self]

-- если P обращается в ноль во всех r i, то произведение всех X - (r i) делит P.
lemma prod_linear_dvd (hr : Set.InjOn r (range n)) {P : ℤ[X]}
    (h : ∀ i < n, P.eval (r i) = 0) : prodLinear r n ∣ P := by
  apply Finset.prod_dvd_of_isRelPrime
  · -- если не совпадают индексы - линейный множитель не делит линейное не делит
    intro i hi j hj hij
    apply (prime_X_sub_C (r i)).irreducible.isRelPrime_iff_not_dvd.mpr
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (fun heq => hij (hr hi hj heq))
  · intro i hi
    rw [dvd_iff_isRoot, IsRoot.def]
    exact h i (mem_range.mp hi)

/- ## 1. Многочлен Q - 1 -/

-- степень полинома 1 - 1
lemma degree_polynom1 : (polynom1 r n).natDegree = n := by
  rw [polynom1, ← C_1, natDegree_sub_C, degree_prod_linear]

-- степень монополинома - 
lemma monic_polynom1 (hn : 1 ≤ n) : (polynom1 r n).Monic := by
  apply (monic_prod_linear r n).sub_of_left
  rw [degree_one, ← natDegree_pos_iff_degree_pos, degree_prod_linear]
  exact hn

lemma eval_polynom1 {i : ℕ} (hi : i < n) :
    (polynom1 r n).eval (r i) = -1 := by
  rw [polynom1, eval_sub, eval_one, eval_prod_linear r n hi, zero_sub]

theorem irreducible_polynom1_of_injOn 
  (hn : 1 ≤ n) 
  (hr : Set.InjOn r (range n)) :
    Irreducible (polynom1 r n) := by
  have hm := monic_polynom1 r n hn
  rw [hm.irreducible_iff_natDegree]
  
  constructor
  
  · rw [← hm.natDegree_pos, degree_polynom1]
    exact hn
  
  · intro A B hA hB hAB
    -- A B - многочлены, hA hB - они унитарные,
    -- A(r i) * B(r i) = -1, поэтому A(r i) + B(r i) = 0.
    have hdvd : prodLinear r n ∣ A + B := by
      apply prod_linear_dvd r n hr
      intro i hi
      have h : A.eval (r i) * B.eval (r i) = -1 := by
        rw [← eval_mul, hAB, eval_polynom1 r n hi]
      rw [eval_add]
      rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' h with h | h <;> omega

    -- Сумма A + B ненулевая, так как оба старших коэффициента равны 1.
    have hne : A + B ≠ 0 := by
      intro h
      have heq : A = -B := eq_neg_of_add_eq_zero_left h
      have hc := hA.leadingCoeff
      rw [heq, leadingCoeff_neg, hB.leadingCoeff] at hc
      omega

    -- n ≤ deg(A + B) ≤ max(deg A, deg B), а deg A + deg B = n.
    have hmax := (natDegree_le_of_dvd hdvd hne).trans (natDegree_add_le A B)
    rw [degree_prod_linear] at hmax
    have hsum : A.natDegree + B.natDegree = n := by
      rw [← hA.natDegree_mul hB, hAB, degree_polynom1]
    omega

theorem irreducible_polynom1 (hn : 1 ≤ n) (hr : Function.Injective r) :
    Irreducible (polynom1 r n) := by
  exact irreducible_polynom1_of_injOn r n hn hr.injOn

/- ## Алгебраическая лемма о знаке делителя Q² + 1 -/

-- Если Q и R отличаются на кратное A, то A делит Q² + 1 и R² + 1 одновременно.
private lemma dvd_sq_add_one {S : Type} [CommRing S] {A Q R : S}
    (h : A ∣ Q ^ 2 + 1) (hd : A ∣ Q - R) : A ∣ R ^ 2 + 1 := by
  have hdiff : A ∣ (Q ^ 2 + 1) - (R ^ 2 + 1) := by
    rw [add_sub_add_right_eq_sub]
    exact hd.trans (sub_dvd_pow_sub_pow Q R 2)
  exact (dvd_iff_dvd_of_dvd_sub hdiff).mp h

-- Делители Q^2+1 над ℚ - имеют один и тот же знак на всей прямой
private lemma same_sign_rat (A Q : ℚ[X]) (h : A ∣ Q ^ 2 + 1) (x y : ℚ) :
    0 ≤ A.eval x * A.eval y := by
  
  by_cases ha : A.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero ha, eval_C, eval_C]
    exact mul_self_nonneg _
  · let R := Q % A
    have hR : R.natDegree < A.natDegree := natDegree_mod_lt Q ha
    have hd : A ∣ Q - R := by
      unfold R
      rw [EuclideanDomain.mod_eq_sub_mul_div, sub_sub_cancel]
      exact dvd_mul_right _ _
    obtain ⟨B, hAB⟩ := dvd_sq_add_one h hd

    -- R² + 1 = A * B, поэтому в любой точке произведение положительно.
    have hpos (t : ℚ) : 0 < A.eval t * B.eval t := by
      rw [← eval_mul, ← hAB, eval_add, eval_pow, eval_one]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one

    -- deg A + deg B = 2 * deg R < 2 * deg A.
    have hlt : B.natDegree < A.natDegree := by
      have hne : A * B ≠ 0 := by
        intro hz
        have hx := hpos x
        rw [← eval_mul, hz, eval_zero] at hx
        exact lt_irrefl _ hx
      obtain ⟨ha', hb'⟩ := mul_ne_zero_iff.mp hne
      have hdeg := congrArg natDegree hAB
      rw [natDegree_add_one, natDegree_pow, natDegree_mul ha' hb'] at hdeg
      omega

    -- У B знак не меняется по индукции. Значит, у A тоже.
    have hB : B ∣ R ^ 2 + 1 := ⟨A, by rw [hAB, mul_comm]⟩
    have ih := same_sign_rat B R hB x y
    have hxy := mul_pos (hpos x) (hpos y)
    rw [mul_mul_mul_comm] at hxy
    exact (pos_of_mul_pos_left hxy ih).le
  
  termination_by A.natDegree
  decreasing_by exact hlt

-- Применяем лемму к многочленам с целыми коэффициентами.
lemma same_sign_int {A Q : ℤ[X]} (h : A ∣ Q ^ 2 + 1) (x y : ℤ) :
    0 ≤ A.eval x * A.eval y := by
  let f := Int.castRingHom ℚ
  have hmap := Polynomial.map_dvd f h
  rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_one] at hmap
  have hxy := same_sign_rat _ _ hmap (f x) (f y)
  rw [eval_map_apply, eval_map_apply, ← map_mul] at hxy
  change (0 : ℚ) ≤ ↑(A.eval x * A.eval y) at hxy
  exact_mod_cast hxy

/- ## 2. Многочлен Q² + 1 -/

-- степень многочлена - 2*n
lemma degree_polynom2 : (polynom2 r n).natDegree = 2 * n := by
  rw [polynom2_eq, natDegree_add_one, natDegree_pow, degree_prod_linear]

-- он унитарный
lemma monic_polynom2 (hn : 1 ≤ n) : (polynom2 r n).Monic := by
  rw [polynom2_eq]
  apply ((monic_prod_linear r n).pow 2).add_of_left
  rw [degree_one, ← natDegree_pos_iff_degree_pos, natDegree_pow, degree_prod_linear]
  omega

-- значения в c_i равны 1
lemma eval_polynom2 {i : ℕ} (hi : i < n) :
    (polynom2 r n).eval (r i) = 1 := by
  rw [polynom2_eq, eval_add, eval_pow, eval_one, eval_prod_linear r n hi]
  simp

-- B - делитель полинома.
-- В каждой точке r i делитель B принимает значение 1 или -1.
-- Знак один и тот же, поэтому все эти значения равны B(r 0) (значению многочлена в точке 0).
lemma factor_eval_eq (hn : 1 ≤ n) {B : ℤ[X]} (hdvd : B ∣ polynom2 r n) :
    ∀ i < n, B.eval (r i) = B.eval (r 0) := by
  have hunit (i : ℕ) (hi : i < n) : B.eval (r i) = 1 ∨ B.eval (r i) = -1 := by
    obtain ⟨A, hAB⟩ := hdvd
    have h : B.eval (r i) * A.eval (r i) = 1 := by
      rw [← eval_mul, ← hAB, eval_polynom2 r n hi]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  intro i hi
  rw [polynom2_eq] at hdvd
  have hsign := same_sign_int hdvd (r i) (r 0)
  have hzero := hunit 0 hn
  rcases hunit i hi with hp | hm
  · rw [hp, one_mul] at hsign
    omega
  · rw [hm, neg_one_mul] at hsign
    omega

-- Если B - s = Q и B делит Q² + 1, то B делит ненулевую константу s² + 1.
private lemma factor_degree_zero {B Q : ℤ[X]} {s : ℤ}
    (hdvd : B ∣ Q ^ 2 + 1) (heq : B - C s = Q) : B.natDegree = 0 := by
  have hd : B ∣ Q - C (-s) := by
    rw [← heq, C_neg, sub_neg_eq_add, sub_add_cancel]
  have hc : B ∣ C ((-s) ^ 2 + 1) := by
    rw [C_add, C_pow, C_1]
    exact dvd_sq_add_one hdvd hd
  have hpos : 0 < (-s) ^ 2 + 1 := add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one
  have hle := natDegree_le_of_dvd hc (C_ne_zero.mpr hpos.ne')
  rw [natDegree_C] at hle
  exact Nat.eq_zero_of_le_zero hle

-- почти готовая теорема - если многочлен-2 и функция инъективна, то он неприводим
theorem irreducible_polynom2_of_injOn (hn : 1 ≤ n) (hr : Set.InjOn r (range n)) :
    Irreducible (polynom2 r n) := by
  have hm := monic_polynom2 r n hn
  -- Достаточно исключить унитарный множитель B степени от 1 до n.
  rw [hm.irreducible_iff_natDegree']
  constructor
  · rw [← hm.natDegree_pos, degree_polynom2]
    omega
  intro A B _ hB hAB hdeg
  rw [Finset.mem_Ioc, degree_polynom2] at hdeg
  have hb : 0 < B.natDegree := hdeg.1
  have hle : B.natDegree ≤ n := by omega
  have hdvd : B ∣ polynom2 r n := ⟨A, by rw [← hAB, mul_comm]⟩
  let s := B.eval (r 0)

  -- Q делит B - s, так как B(r i) = s при всех i < n.
  have hQ : prodLinear r n ∣ B - C s := by
    apply prod_linear_dvd r n hr
    intro i hi
    rw [eval_sub, eval_C, factor_eval_eq r n hn hdvd i hi]
    exact sub_self _

  -- Оба многочлена унитарны, и степень B - s не больше степени Q.
  have hmB : (B - C s).Monic := by
    apply hB.sub_of_left
    exact lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.mp hb)
  have heq : B - C s = prodLinear r n := by
    apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_linear r n) hmB hQ
    rw [natDegree_sub_C, degree_prod_linear]
    exact hle
  rw [polynom2_eq] at hdvd
  exact hb.ne' (factor_degree_zero hdvd heq)

theorem irreducible_polynom2 (hn : 1 ≤ n) (hr : Function.Injective r) :
    Irreducible (polynom2 r n) := by
  exact irreducible_polynom2_of_injOn r n hn hr.injOn

/- ## от кольца ℤ[x] к кольцу ℚ[x] (по лемме Гаусса) -/

theorem gauss_lemme (P : ℤ[X]) (hp : P.IsPrimitive) :
    Irreducible P ↔ Irreducible (P.map (Int.castRingHom ℚ)) := by
  exact Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp

theorem first_over_rat (hn : 1 ≤ n) (hr : Function.Injective r) :
    Irreducible ((polynom1 r n).map (Int.castRingHom ℚ)) := by
  rw [← gauss_lemme _ (monic_polynom1 r n hn).isPrimitive]
  exact irreducible_polynom1 r n hn hr

theorem second_over_rat (hn : 1 ≤ n) (hr : Function.Injective r) :
    Irreducible ((polynom2 r n).map (Int.castRingHom ℚ)) := by
  rw [← gauss_lemme _ (monic_polynom2 r n hn).isPrimitive]
  exact irreducible_polynom2 r n hn hr
