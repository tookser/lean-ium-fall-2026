import Init.Classical
/-!
# Seminar 7
Axioms and computation. Quotients.
-/
-- HW status: partially DONE (except last 2 problems)

/- Propositional extensionality -/

#check_failure (rfl : True = (True ∧ True))

example : True ↔ (True ∧ True) :=
  ⟨λ _ ↦ ⟨trivial, trivial⟩, λ _ ↦ trivial⟩

#print propext

theorem thm₁ {P : Prop → Prop} (h : a ↔ b) : P a ↔ P b := by
  replace h := propext h
  rw [h]

#print axioms thm₁
#print thm₁

theorem thm₂ {P : Prop → Prop} (h : a ↔ b) : P a ↔ P b := by
  rw [h]

#print axioms thm₂
#print thm₂


/- Functional extensionality -/

def f  (n : Nat) := n
def g  (n : Nat) := 0 + n
def g' (n : Nat) := n + 0

#check_failure (rfl : f = g)
#check (rfl : f = g')

theorem f_eq_g_ext (n : Nat) : f n = g n := by
  induction n
  simp [f, g]
  simp [f, g]

#check funext
#print axioms funext
#print axioms Quot.sound

theorem f_eq_g : f = g :=
  funext f_eq_g_ext

#print axioms f_eq_g_ext
#print axioms f_eq_g

theorem f_eq_g' : f = g := by
  funext
  apply f_eq_g_ext

-- The type of all subsets of a type A

def Set (α : Type) : Type := α → Prop
def mem (a : α) (x : Set α) : Prop := x a
infix:50 (priority := high) "∈" => mem

theorem set_ext (h : ∀ a : α, a ∈ x ↔ a ∈ y) : x = y :=
  funext (λ a ↦ propext (h a))


/- Quotients -/

#print Quot

def mod7Rel (x y : Nat) : Prop := x % 7 = y % 7

#check Quot mod7Rel
#check (Quot.mk mod7Rel 4)

#print Quot.ind
#print Quot.lift

def decide_mod7Rel (x : Nat) : Bool := x % 7 = 0

theorem decide_mod7Rel_respects (a b : Nat) (h : mod7Rel a b) : decide_mod7Rel a = decide_mod7Rel b := by
  simp only [mod7Rel, decide_mod7Rel] at *
  rw [h]

#check (Quot.lift decide_mod7Rel decide_mod7Rel_respects)

example (a : Nat) :
  Quot.lift decide_mod7Rel decide_mod7Rel_respects (Quot.mk mod7Rel a) =
  decide_mod7Rel a :=
  rfl

#check (rfl : mod7Rel 4 11)
#check_failure (rfl : Quot.mk mod7Rel 4 = Quot.mk mod7Rel 11)

#print Quot.sound

theorem eq_4_11_mod7 : Quot.mk mod7Rel 4 = Quot.mk mod7Rel 11 := by
  apply Quot.sound
  rfl

#print axioms eq_4_11_mod7
#print funext

#print Setoid

instance NatMod7 : Setoid Nat where
  r := mod7Rel
  iseqv := {
    refl := by intro; rfl
    symm := by simp only [mod7Rel]; intro x y h; symm; apply h
    trans := by simp only [mod7Rel]; intro x y z h₁ h₂; apply Eq.trans h₁ h₂
  }

#check (rfl : 4 ≈ 11)

#print Quotient
#check Quotient.mk NatMod7 4


/- Choice -/

#print Nonempty

example (α : Type) : Nonempty α ↔ ∃ _ : α, True :=
  ⟨λ ⟨x⟩ ↦ ⟨x, trivial⟩, λ ⟨x, _⟩ ↦ ⟨x⟩⟩

#print Classical.choice

noncomputable def indefiniteDescription
  {p : α → Prop} (h : ∃ x : α, p x) : {x : α // p x} :=
  Classical.choice (let ⟨x, px⟩ := h; ⟨⟨x, px⟩⟩)

#print axioms indefiniteDescription

noncomputable def choose {p : α → Prop} (h : ∃ x, p x) : α :=
  (indefiniteDescription h).val

theorem choose_spec {p : α → Prop} (h : ∃ x, p x) : p (choose h) :=
  (indefiniteDescription h).property


/- Diaconescu's theorem -/

theorem em (p : Prop) : p ∨ ¬ p :=
  let U (x : Prop) := (x =  True) ∨ p
  let V (x : Prop) := (x = False) ∨ p
  have exU : ∃ x : Prop, U x := ⟨True, Or.inl rfl⟩
  have exV : ∃ x : Prop, V x := ⟨False, Or.inl rfl⟩
  let u : Prop := choose exU
  let v : Prop := choose exV
  have u_spec : U u := choose_spec exU
  have v_spec : V v := choose_spec exV
  have not_uv_or_p : u ≠ v ∨ p :=
    sorry
  have p_to_uv : p → u = v := by
    sorry
  sorry

#print axioms em
#check Classical.em
#print Classical.em
#print axioms Classical.em

theorem propComplete (p : Prop) : p = True ∨ p = False :=
  match em p with
  | .inl hp =>
    Or.inl (propext (Iff.intro (λ _ ↦ True.intro) (λ _ ↦ hp)))
  | .inr hn =>
    Or.inr (propext (Iff.intro hn False.elim))


/- Decidable -/

#print Decidable
#print Decidable.em

example : 2 + 2 ≠ 5 := by decide

#print DecidableEq

example (n m : Nat) : n = m ∨ n ≠ m := by apply Decidable.em

#print ite

def foo (n m : Nat) : Nat :=
  if n = m then 0 else n + m


/- Native evaluation -/

-- set_option maxRecDepth 5000

theorem big_list_sum : (List.range 1_001).sum = 500_500 := by
  -- decide
  decide +native

#print axioms big_list_sum
#print big_list_sum._native.decide.ax_1_1


/- sorry -/

#check sorryAx

theorem bad : False := sorry

#print axioms bad


/- Summary

Kernel primitive type constructions:
- Universes: Sort u : Sort (u + 1)
- Dependent functions: (x : α) → β x
- Inductive types and families
- Quotient types: Quot r

Import kernel principles:
- Non-cumulativity of Sorts
- Definitional proof irrelevance
- Impredicativity of Prop
- Restricted elimination from Prop

Standrad library logical axioms are:
- propext {a b : Prop} : (a ↔ b) → a = b
- Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} :
    r a b → Quot.mk r a = Quot.mk r b
- Classical.choice.{u} {α : Sort u} : Nonempty α → α

Derived principles:
- funext.{u, v} {α : Sort u} {β : α → Sort v}
    {f g : (x : α) → β x} (h : ∀ (x : α), f x = g x) : f = g
  follows from Quot.sound
- Classical.em (p : Prop) : p ∨ ¬p
  follows from propext, Quot.sound and Classical.choice

Additional axioms:
- sorryAx.{u} (α : Sort u) (synthetic : Bool) : α
- Native evaluation axioms
-/


/-!
# Exercises
-/

section hw

  noncomputable example   {f : α → β} (hf : Function.Surjective f):
      {g : β → α // Function.RightInverse g f} := by
        constructor
        · intro y
          exact Classical.choose_spec (hf y)

  def choice_from_surjective_right_inverse {α : Type}
      (h : ∀ {α β : Type}  {f : α → β}, Function.Surjective f →
          {g : β → α // Function.RightInverse g f}) :
      Nonempty α → α := by
        intro nonempty
        have β := Unit
        let sur: α→Unit := λ a ↦ ()
        have sur_proof: Function.Surjective sur := by
          unfold Function.Surjective
          intro b
          obtain ⟨ a ⟩ := nonempty
          have ha: sur a = b := rfl
          exact ⟨ a,  ha⟩ 
        
          
        have hh := (h sur_proof).val
        exact (hh ())
        

  /--
  info: 'choice_from_surjective_right_inverse' does not depend on any axioms
  -/
  #guard_msgs in
  #print axioms choice_from_surjective_right_inverse


  inductive step : List Bool → List Bool → Prop where
  | cancel (u v : List Bool) : step (u ++ false :: true :: v) (u ++ v)

  abbrev B : Type := Quot step

  -- Equivalence class of empty list is 1
  instance : OfNat B 1 where
    ofNat := Quot.mk step []


    
  -- Lift list contactenation to B
  instance : Mul B where
    mul := Quot.lift
      (λ l1 ↦ Quot.lift
        (λ l2 ↦ Quot.mk step (l1 ++ l2))
        (λ b1 b2 h ↦ by
          cases h with
          | cancel u v =>
            apply Quot.sound
            rw [← List.append_assoc, ← List.append_assoc]
            exact step.cancel (l1 ++ u) v))
      (λ a1 a2 h ↦ by
        funext y
        induction y using Quot.ind with
        | mk l2 =>
          cases h with
          | cancel u v =>
            apply Quot.sound
            rw [List.append_assoc, List.append_assoc]
            exact step.cancel u (v ++ l2))

  example (x y z : B) : x * y * z = x * (y * z) := by
    induction x using Quot.ind with
    | mk l1 =>
      induction y using Quot.ind with
      | mk l2 => 
        induction z using Quot.ind with
        | mk l3 => 
          
          exact congrArg (Quot.mk step) (List.append_assoc l1 l2 l3)
          -- apply Quot.sound
          
          
  
          

  example (x : B) : x * 1 = x := by
    induction x using Quot.ind with
      | mk l1 =>
        have t : ((1:B)= Quot.mk step []) := by rfl
        rw [t]
        apply congrArg (Quot.mk step)
        exact List.append_nil l1
        
        
        

  example (x : B) : 1 * x = x := by
    induction x using Quot.ind with
      | mk l1 =>
        have t: ((1:B)= Quot.mk step []) := by rfl
        rw [t]
        apply congrArg (Quot.mk step)
        exact List.nil_append l1

  def L : B := Quot.mk step [false]
  def R : B := Quot.mk step [true]

  example : L * R = 1 := by
    have l: L = Quot.mk step [false] := by rfl
    have r: R = Quot.mk step [true] := by rfl
    have one: Quot.mk step [false, true] = (1:B) := by 
      have tt := (step.cancel [] [])
      rw [List.nil_append, List.nil_append] at tt
      apply Quot.sound
      assumption
      
    rw [l, r, <- one]
    rfl
    
  -- def t_1_1 := {t : B // t = R*L}
  
    
  def inv_func : List Bool → Nat × Nat
    | [] => (0, 0)
    | true :: xs =>
        let (r, l) := inv_func xs
        (r + 1, l)
    | false :: xs =>
        let (r, l) := inv_func xs
        match r with
        | 0     => (0, l + 1)
        | r' + 1 => (r', l)
        
  -- штука которая верифицирует что инвариант сохраняется при применении step
  theorem eval_step (h : step w1 w2) : inv_func w1 = inv_func w2 := by
    cases h with
    | cancel u v =>
      induction u with
      | nil =>
        simp [inv_func]
      | cons head tail ih =>
        cases head with
        | true =>
          simp [inv_func]
          constructor
          · apply congrArg Prod.fst ih
          · apply congrArg Prod.snd ih
        | false =>
          simp [inv_func]
          rw [ih]
              
  def invB : B → Nat × Nat :=
    Quot.lift inv_func (fun _ _ h => eval_step h)


  example : R * L ≠ 1 := by
    have h1 : invB (R * L) = (1, 1) := rfl
    have h2 : invB 1 = (0, 0) := rfl 
    intro t
    have h3 : invB (R*L) = invB 1 := congrArg invB t
    rw [h1, h2] at h3
    contradiction

  -- как работает
  #eval inv_func [true, true, true, false, false]  -- (3, 2)
  #eval inv_func [false, true]  -- (0, 0)
  
  instance : Pow B Nat where
    pow :=
      let rec pow' b
        | 0     => 1
        | n + 1 => (pow' b n) * b
      pow'
  
  def normalForm (p : Nat × Nat) : List Bool :=
    List.replicate p.1 true ++ List.replicate p.2 false
  
  
  
-- любой список в B равен своей нормальной форме
theorem to_normalForm (w : List Bool) :
    Quot.mk step w = Quot.mk step (normalForm (inv_func w)) := by
  -- функция добавления b:Bool в начало B
  let push (b : Bool) : B → B := Quot.lift (fun l => Quot.mk step (b :: l))
    (fun _ _ h => Quot.sound (by cases h with | cancel u v => simpa using step.cancel (b :: u) v))
  induction w with
  | nil => rfl
  | cons head tail ih =>
    change push head (Quot.mk step tail) = _
    rw [ih]
    cases head with
    | true =>
      simp only [push, inv_func, normalForm, List.replicate]
      rfl
    | false =>
      simp only [push, inv_func]
      generalize hn : (inv_func tail).1 = n
      cases n with
      | zero =>
        simp [normalForm, List.replicate]
        grind
      | succ r =>
        simp [normalForm] 
        rw [hn]
        generalize hn2 : (inv_func tail).2 = n2
        rw [List.replicate_succ]
        simp only [List.cons_append]
        generalize hn3 : (List.replicate r true ++ List.replicate n2 false) = n3
        apply Quot.sound
        exact step.cancel [] n3        
        
        
  theorem invB_injective {x y : B} (h : invB x = invB y) : x = y := by
    -- 1. Раскрываем x и y до списков w₁ и w₂
    rcases x with ⟨w₁⟩
    rcases y with ⟨w₂⟩
    simp [invB] at h

    rw [to_normalForm w₁, to_normalForm w₂]
    congr 1
  
    simp [normalForm]
    rw [h]

  @[simp] theorem mul_mk (l1 l2 : List Bool) : 
  ((Quot.mk step l1 : B) * (Quot.mk step l2 : B)) = (Quot.mk step (l1 ++ l2)) := rfl
  @[simp] theorem one_eq : (1 : B) = Quot.mk step [] := rfl
  @[simp] theorem R_eq : R = Quot.mk step [true] := rfl
  @[simp] theorem L_eq : L = Quot.mk step [false] := rfl
  @[simp] theorem invB_mk (w : List Bool) : invB (Quot.mk step w) = inv_func w := rfl

  @[simp] theorem invB_pow (m n : Nat) : invB (R ^ m * L ^ n) = (m, n) := by
    have h1 : invB (R^m) = (m, 0) := by sorry
    
    have h2 : invB (L^n) = (0, n) := by sorry
    
    generalize hrr : R^m = rr at h1
    generalize hll : L^n = ll at h2
    sorry
    
    
  
  example (x : B) : ∃ m n : Nat, x = R ^ m * L ^ n := by
    rcases x with ⟨ w ⟩ 
    simp only [R_eq, L_eq]
    sorry
    
    

  example (m n m' n' : Nat) :
      R ^ m * L ^ n = R ^ m' * L ^ n' →
      m = m' ∧ n = n' := by
    sorry
end hw
