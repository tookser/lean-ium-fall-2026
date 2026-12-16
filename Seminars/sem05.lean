
/-!
# Seminar 5
Propositional equality
-/

-- HW status: DONE

/- Mutual inductive types -/

mutual
  inductive Even : Nat → Prop where
  | zero : Even 0
  | succ : (n : Nat) → Odd n → Even (n + 1)

  inductive Odd : Nat → Prop where
  | succ : (n : Nat) → Even n → Odd (n + 1)
end

#check Even.rec
#check Odd.rec

example {n : Nat} (h : Even n) : Even (n + 2) :=
  Even.succ (n + 1) (Odd.succ n h)

/- Equality -/

inductive Eq' {α : Type} (a : α) : α → Prop where
  | refl : Eq' a a

#check Eq'.casesOn
#check Eq'.rec

theorem Eq'.symm {α : Type} {a: α} : Eq' a a :=
  Eq'.refl

theorem Eq'.symm {α : Type} {a b : α} (h : Eq' a b) : Eq' b a :=
  Eq'.rec Eq'.refl h

theorem Eq'.trans {α : Type} {a b c : α} (h₁ : Eq' a b) (h₂ : Eq' b c) : Eq' a c :=
  Eq'.rec h₁ h₂

theorem Eq'.congrArg {α β : Type} {a₁ a₂ : α}
  (f : α → β) (h : Eq' a₁ a₂) : Eq' (f a₁) (f a₂) := by
    cases h
    exact Eq'.refl



#print Eq
#check rfl
#check (0 = 0)
#check (0 = 1)

example : 2 + 2 = 4 := rfl
example (n : Nat) : n + 0 = n := rfl
-- example (n : Nat) : 0 + n = n := rfl

/- rw -/

section rw
  variable (a b c : Nat) (f : Nat → Nat)

  example (h₁ : f 0 = 0) (h₂ : a = 0) : f a = 0 := by
    rw [h₂]
    rw [h₁]

  example (h₁ : f 0 = 0) (h₂ : a = 0) :
      f a = 0 := by
    rw [h₂, h₁]

  example (p : Nat → Prop) (q : Prop) (h : q → a = b)
          (h' : p b) (hq : q) : p a := by
    rw [h hq]; assumption --rwa [h hq]

  example (h₁ : a = b) (h₂ : f a = 0) : f b = 0 := by
    rw [←h₁, h₂]

  example : a + b + c = a + c + b := by
    rw [Nat.add_assoc, Nat.add_comm b, ← Nat.add_assoc]

  example : a + b + c = a + c + b := by
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm b]

  example : a + b + c = a + c + b := by
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm _ b]

  example : a + b + c = a + c + b := by
    rw?

  example (h : a + 0 = 0) : f a = f 0 := by
    rw [Nat.add_zero] at h
    rw [h] at ⊢

  example : (a + b)^2 = a^2 + 2 * a * b + b^2 := by
    sorry

end rw

/- simp -/
/- https://leanprover-community.github.io/extras/simp.html -/

section simp
  variable (a b c : Nat)

  -- try this
  -- set_option trace.Meta.Tactic.simp.rewrite true

  example : (a + 0) * (0 + b * 1 + c * 0) = a * b := by
    simp

  example (p : Nat → Prop) (h : p (a * b))
          : p ((a + 0) * (0 + b * 1 + c * 0)) := by
    simp; assumption -- simpa

  example (p : Nat → Prop) (h : p ((a + 0) * (0 + b * 1 + c * 0)))
          : p (a * b) := by
    simp at h; assumption

  example : (a + 0) * (0 + b * 1 + c * 0) = a * b := by
    simp?

  -- try commenting this
  attribute [local simp] Nat.add_comm
  example : a + b = b + a := by simp

  def f (m n : Nat) : Nat :=
    m + n + m

  example {m n : Nat} (h : n = 1) (h' : 0 = m) : (f m n) = n := by
    simp [h, ← h', f]

  /- Simp hygiene -/

  -- Do not use simp in the middle of the proof, use simp only
  example (n m : Nat) (h : n + n = m) : n * 2 + 0 = m := by
    simp
    rw [Nat.mul_two]
    exact h

  -- Use args in "simp normal form" is possible
  example (m n : Nat) (h : m ≤ n) :
    n - m + m = n := by
    simp [h]

  end simp


/- calc mode -/
section calc'
  variable (a b c d e : Nat)

  example
      (h1 : a = b)
      (h2 : b = c + 1)
      (h3 : c = d)
      (h4 : e = 1 + d) :
      a = e :=
    calc
      a = b      := by rw [h1]
      _ = c + 1  := by rw [h2]
      _ = d + 1  := by rw [h3]
      _ = 1 + d  := by rw [Nat.add_comm]
      _ = e      := by rw [h4]

  example (h1 : a = b) (h2 : b ≤ c) (h3 : c + 1 < d) : a < d :=
    calc
      a = b     := h1
      _ < b + 1 := Nat.lt_succ_self b
      _ ≤ c + 1 := Nat.succ_le_succ h2
      _ < d     := h3

  example (x y : Int): (x - y) * (x + y) = x^2 - y^2 := by
    sorry

end calc'

/- tactics for inductive types -/

section induction

  -- cases
  example (a : Nat) (h : a ≠ 0) : a.succ.pred = a := by
    cases a
    case zero =>
      apply absurd rfl h
    case succ b =>
      rfl

  theorem Nat.zero_add' (a : Nat) : 0 + a = a := by
    cases a
    case zero => rfl
    case succ a => rw [Nat.add_succ, Nat.zero_add']

  --induction
  theorem Nat.zero_add'' (a : Nat) : 0 + a = a := by
    induction a
    case zero => rfl
    case succ a ih => rw [Nat.add_succ, ih]

  theorem Nat.add_assoc' (a b c : Nat) : a + b + c = a + (b + c) := by
    sorry

  #check Nat.mod.inductionOn
  example (a : Nat) {b : Nat} (h : b > 0) : a % b < b := by
    induction a, b using Nat.mod.inductionOn with
    | ind a b h₁ ih =>
      rw [Nat.mod_eq_sub_mod h₁.2]
      exact ih h
    | base a b h₁ =>
      have : ¬ 0 < b ∨ ¬ b ≤ a := Iff.mp (Decidable.not_and_iff_or_not ..) h₁
      match this with
      | Or.inl h₁ => exact absurd h h₁
      | Or.inr h₁ =>
        have hgt : b > a := Nat.gt_of_not_le h₁
        rwa [← Nat.mod_eq_of_lt hgt] at hgt

  -- injection
  example (a b c: Nat) (h : a.succ.succ = b.succ.succ)
          : a + c = b + c := by
    injection h with h'
    injection h' with h''
    rw [h'']

  example (a b : Nat) (h : a.succ = 0) : b = b + 7 := by
    injection h

  example (a b : Nat) (h : a.succ = 0) : b = b + 7 := by
    contradiction

end induction

/-!
# Exercises
-/
section hw
  -- Define sumTo n k := 1 + ... + n
  def sumTo (n : Nat) : Nat := match n with
  | 0 => 0
  | k + 1 => sumTo k + (k + 1)

  #check sumTo 4
  #eval sumTo 4

  theorem gauss :
      ∀ n : Nat, 2 * sumTo n = n * (n + 1) := by
      intro n
      induction n
      case zero => rfl
      case succ i ih =>
      rw [sumTo]
      rw [Nat.left_distrib]
      rw [ih]

      repeat' (first | rw [Nat.left_distrib] | rw [Nat.right_distrib])
      simp only [Nat.mul_one, Nat.one_mul]
      grind

  theorem lemme: ∀ t : Nat, t >= 3 → 2*t+1 <= 2^t := by
      intro t
      intro uneq
      induction t
      case zero => simp only [Nat.pow_zero, Std.le_refl]
      case succ i h => grind

  theorem lemme2: ∀ t : Nat, t <= 2^t := by
    intro t
    induction t
    case zero => grind
    case succ => grind


  theorem lemme3(k : Nat) :
      ∃ M : Nat, ∀ n : Nat, M ≤ n → n * 2^k ≤ 2^n := by
    induction k with
    | zero =>
        simp only [Nat.pow_zero, Nat.mul_one]
        exists 1
        intro n hn
        exact lemme2 n

    | succ kk ind =>
        obtain ⟨M, hM⟩ := ind

        exists M + 4
        intro n hn

        have hn2 : M ≤ n - 2 := by omega
        have hle : n ≤ 2 * (n - 2) := by omega

        calc
          n * 2 ^ (kk + 1)
              = n * (2 ^ kk * 2) := by grind
          _ ≤ (2 * (n - 2)) * (2 ^ kk * 2) :=
              Nat.mul_le_mul_right (2 ^ kk * 2) hle
          _ = ((n - 2) * 2 ^ kk) * 4 := by grind
          _ ≤ 2 ^ (n - 2) * 4 :=
              Nat.mul_le_mul_right 4 (hM (n - 2) hn2)
          _ = 2 ^ n := by
              calc
                2 ^ (n - 2) * 4
                    = 2 ^ (n - 2) * 2 ^ 2 := by grind
                _ = 2 ^ ((n - 2) + 2) := by grind
                _ = 2 ^ n := by
                    rw [show (n - 2) + 2 = n by omega]


  theorem exp_growth :
      ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → n^k ≤ 2^n := by
      intro k

      induction k using Nat.strongRecOn with
      | ind t ih =>
        match t with
        | 0 =>
        exists 1
        intro nn
        rw [Nat.pow_zero]
        grind
        | 1 =>
         exists 1
         intro nn
         rw [Nat.pow_one]
         intro _
         apply lemme2 nn
        | Nat.succ (Nat.succ i) =>
          obtain ⟨N₁, hN₁⟩ := ih (Nat.succ i) (by omega)

          obtain ⟨N₂, hN₂⟩ :=
            lemme3 (2 * Nat.succ (Nat.succ i))

          refine ⟨2 * max N₁ N₂ + 2, ?_⟩
          intro n hn

          let m := n / 2

          have hm : max N₁ N₂ ≤ m := by
            dsimp [m]
            omega

          have hm₁ : N₁ ≤ m :=
            by grind

          have hm₂ : N₂ ≤ m :=
            by grind

          have hn4 : n ≤ 4 * m := by
            dsimp [m]
            omega

          have hfactor :
              (4 * m) ^ Nat.succ (Nat.succ i) =
                m ^ Nat.succ i *
                  (m * 2 ^ (2 * Nat.succ (Nat.succ i))) := by
            rw [Nat.mul_comm]
            rw [Nat.mul_pow]
            rw [Nat.pow_succ]
            rw [show 4 = 2^2 by rfl]
            rw [Nat.pow_mul]
            rw [Nat.add_one]
            rw [Nat.mul_assoc]



          have hprod :
              (4 * m) ^ Nat.succ (Nat.succ i) ≤ 2 ^ m * 2 ^ m := by
            rw [hfactor]
            exact Nat.mul_le_mul (hN₁ m hm₁) (hN₂ m hm₂)

          calc
            n ^ Nat.succ (Nat.succ i)
                ≤ (4 * m) ^ Nat.succ (Nat.succ i) := by
                  have fff: n ≤ 4*m  := by grind
                  have n0: n > 0 := by grind
                  apply Nat.pow_le_pow_left fff

            _ ≤ 2 ^ m * 2 ^ m := hprod
            _ = 2 ^ (m + m) := by rw [Nat.pow_add']
            _ ≤ 2 ^ n := by
                  dsimp [m]
                  rw [propext (Nat.pow_le_pow_iff_right Nat.le.refl)]
                  omega

  -- Might be useful:
  #check Nat.mul_mod_right
  #check Nat.mul_mod
  #check Nat.dvd_of_mod_eq_zero
  #check Nat.mod_two_eq_zero_or_one
  #check Nat.strongRecOn

  theorem sqrtTwoStep :
      ∀ a b : Nat, a ^ 2 = 2 * b ^ 2 →
      ∃ c : Nat, a = 2 * c ∧ b ^ 2 = 2 * c ^ 2 := by
    intro a b
    if ha : a % 2 = 0 then
      let t := a / 2
      have eq: a= 2*t := by
        omega
      if hb : b % 2 = 0 then
        let tt := b / 2
        have eqb: b=2*tt := by omega
        intro f

        rw [eq, Nat.mul_pow, Nat.pow_two] at f
        exists t
        apply And.intro
        · exact eq
        · omega
      else
        intro main
        let tt := b/2
        have eqb : b=2*tt+1 := by omega
        rw [eq] at main
        rw [eqb] at main
        rw [Nat.pow_two] at main
        rw [Nat.pow_two] at main
        rw [Nat.right_distrib] at main
        rw [Nat.left_distrib] at main
        rw [Nat.left_distrib] at main
        rw [Nat.left_distrib] at main
        rw [Nat.left_distrib] at main
        rw [Nat.left_distrib] at main


        let f: 2*t*(2*t) = 4*t*t := by grind
        rw [f] at main
        repeat rw [<- Nat.left_distrib 2] at main
        repeat rw [Nat.one_mul] at main
        repeat rw [<- Nat.mul_assoc] at main

        repeat rw [Nat.mul_assoc] at main
        rw [<- Nat.add_assoc] at main

        repeat rw [<- Nat.left_distrib] at main
        rw [Nat.left_distrib 2 _ 1] at main

        rw [<- Nat.mul_assoc 2 2] at main
        omega

    else  -- odd
      let t := a / 2
      have eq: a=2*t + 1 := by
        omega

      rw [eq]
      rw [Nat.pow_two]
      rw [Nat.left_distrib]
      rw [Nat.right_distrib]
      rw [Nat.right_distrib]
      rw [Nat.one_mul]
      rw [Nat.one_mul]
      rw [Nat.mul_one]
      rw [<- Nat.add_assoc]
      rw [Nat.mul_assoc]
      rw [<- Nat.left_distrib 2 _ _]
      rw [<- Nat.left_distrib 2 _ _]
      intro ttt
      omega



  theorem sqrtTwoIrrational: ∀ a b : Nat, 0 < b → a^2 ≠ 2 * b^2 := by
    intro a b
    intro t
    intro utv
    induction a using Nat.strongRecOn generalizing b with
    | ind i ih =>
      obtain ⟨c, hC⟩ := sqrtTwoStep i b utv -- hC : i = 2 * c

      have eq2 : b^2 = 2 * c^2 := by
        rw [hC.right] at utv
        omega

      have c0 : 0 < c := by
        by_cases hc : c = 0
        · rw [hc] at eq2
          simp at eq2
          omega
        · omega

      have bi : b < i := by
        have f: b^2 > 0 := by grind
        have ff: b^2 < i^2 := by grind
        have fff: 2 ≠ 0 := by grind
        apply (Nat.pow_lt_pow_iff_left fff).mp ff

      exact ih b bi c c0 eq2


end hw
