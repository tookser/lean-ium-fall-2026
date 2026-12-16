/-!
# Seminar 4
Inductive types
-/

-- HW status: DONE

/- Simple enumerations -/
inductive Bool' : Type where
  | false : Bool'
  | true: Bool'

#check Bool'.false
#check Bool'.true
#check Bool'.casesOn
#print Bool'.casesOn
#check Bool'.rec
#print Bool'.rec

def Bool'.not (b : Bool') : Bool' :=
  Bool'.casesOn Bool'.true Bool'.false b

#eval Bool'.true.not
#eval Bool'.false.not


/- Can't use recursos directly:
def Bool'.not' (b : Bool') : Bool' :=
  Bool'.rec Bool'.true Bool'.false b
-/

def Bool'.not' (b : Bool') : Bool' :=
  match b with
  | false => true
  | true  => false

#eval Bool'.true.not'
#eval Bool'.false.not'
#print Bool'.not'

set_option pp.all true
#print Bool'.not'
#check Bool'.not'.match_1
#print Bool'.not'.match_1
set_option pp.all false

def Bool'.and (a b : Bool') : Bool' :=
  match a, b with
  | false, false => false
  | false, true  => false
  | true , false => false
  | true , true  => true

def Bool'.and' (a b : Bool') : Bool' :=
  match a, b with
  | false, false
  | false, true
  | true , false => false
  | true , true  => true

def Bool'.and'' (a b : Bool') : Bool' :=
  match a, b with
  | true , true  => true
  | _    , _     => false

def Bool'.and''' : Bool' → Bool' → Bool'
  | true, true => true
  | _, _       => false

#print Bool

inductive Unit' : Type where
  | unit

#check Unit'.casesOn
#check Unit'.rec

#print Unit
#print PUnit
#check ()

inductive Empty' where

#check Empty'.casesOn
#check Empty'.rec
#print Empty

#print True
#print False

/- Parameters -/
inductive PointNatNat where
  | mk : Nat → Nat → PointNatNat

#check PointNatNat.casesOn
#check PointNatNat.rec

def PointNatNat.fst (x : PointNatNat) : Nat :=
  match x with
  | mk a _ => a

def PointNatNat.snd (x : PointNatNat) : Nat :=
  let ⟨_, b⟩ := x; b

structure PointNatNat' : Type where
  mk ::
  fst : Nat
  snd : Nat

inductive Prod' (α β : Type) : Type where
  | mk : α → β → Prod' α β

#check Prod'.mk
#check Prod'.casesOn
#check Prod'.rec

#print Prod
#print And

inductive Sum' (α β : Type) where
  | inl (a : α)
  | inr (a : β) : Sum' α β

#check Sum'.casesOn
#check Sum'.rec

#print Sum
#print Or

#print Exists
#print Subtype

/- Recursion -/

inductive Nat' where
  | zero : Nat'
  | succ : Nat' → Nat'

#check Nat'.casesOn
#check Nat'.rec

def Nat'.add (m n : Nat') : Nat' :=
  match n with
  | zero => m
  | Nat'.succ n => (Nat'.add m n).succ

#eval Nat'.add Nat'.zero.succ.succ Nat'.zero.succ.succ

#print Nat
#print Nat.add

partial def f (m : Nat) : Nat := f m
unsafe def absurd' (a : Nat) : False := absurd' a

inductive List' (α : Type) : Type where
  | nil : List' α
  | cons : α → List' α → List' α

#print List'.casesOn
#print List'.rec

def concat {α : Type} (x y : List' α) : List' α :=
  match x with
  | List'.nil => y
  | List'.cons a x => List'.cons a (concat x y)

inductive empty : Type where
  | mk : empty → empty

inductive good : Type where
  | x : good
  | y : (Nat → good) → good

/-
inductive bad : Type where
  | x : bad
  | y : (bad → Nat) → bad -/

/- W-Types -/

inductive W (A : Type) (B : A → Type) : Type where
  | sup (a : A) (f : B a → W A B)

abbrev WNat : Type :=
  let B (b : Bool) :=
    match b with
    | false => Empty
    | true  => Unit
  W Bool B

def WNat.zero : WNat := W.sup false Empty.elim
def WNat.succ (n : WNat) : WNat := W.sup true (λ _ ↦ n)

abbrev WList (α : Type) : Type :=
  let B (b : Unit ⊕ α) :=
    match b with
    | Sum.inl _ => Empty
    | Sum.inr _  => Unit
  W (Unit ⊕ α) B

def WList.nil {α : Type} : WList α :=
  W.sup (Sum.inl ()) Empty.elim
def WList.cons {α : Type} (x : α) (xs : WList α) : WList α :=
  W.sup (Sum.inr x) (λ _ ↦ xs)

/- Inductive families -/
inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons : α → {n : Nat} → Vec α n → Vec α (n + 1)

#check Vec.casesOn
#check Vec.rec

inductive Eq' {α : Type} (a : α) : α → Prop where
  | refl : Eq' a a

#check Eq'.casesOn
#check Eq'.rec

theorem Eq'.symm {α : Type} {a b : α} (h : Eq' a b) : Eq' b a :=
  Eq'.rec Eq'.refl h

theorem Eq'.trans {α : Type} {a b c : α} (h₁ : Eq' a b) (h₂ : Eq' b c) : Eq' a c :=
  Eq'.rec h₁ h₂

#print Eq
#check rfl
#check (0 = 0)
#check (0 = 1)

#check Eq.symm

example : 2 + 2 = 4 := rfl
example (n : Nat) : n + 0 = n := rfl
-- example (n : Nat) : 0 + n = n := rfl

theorem foo (n : Nat) : 0 + n = n :=
  match n with
  | 0 => rfl
  | n+1 => congrArg Nat.succ (foo n)

/- Mutual induction -/
mutual
  inductive Even : Nat → Prop where
  | zero : Even 0
  | succ : (n : Nat) → Odd n → Even (n + 1)

  inductive Odd : Nat → Prop where
  | succ : (n : Nat) → Even n → Odd (n + 1)
end

example {n : Nat} (h : Even n) : Even (n + 2) :=
  Even.succ (n + 1) (Odd.succ n h)

/-!
# Exercises
-/
section hw
  abbrev Var := Nat

  /- Define the type of propositional formulas:
    if φ and ψ are formulas, so are φ → ψ -/
  inductive Form: Type where
    | false: Form
    | true: Form
    | mk: Form → Form → Form
    | ofNat: Var → Form

  /- Define a boolean evaluation of a formula -/
  def eval (v : Var → Bool) (φ : Form) : Bool :=
    match φ with
    | Form.false => false
    | Form.true => true
    | Form.mk a b => (eval v a).not || (eval v b)
    | Form.ofNat i => v i


  def test_var: (v: Var) → Bool :=  -- для теста
    λ v => match v with
    | 0 => true
    | 1 => false
    | 2 => true
    | 3 => false
    | _ => false

  #eval test_var 1
  #eval test_var 2

  #eval eval test_var (Form.mk (Form.ofNat 1) (Form.ofNat 0))  -- true
  #eval eval test_var (Form.mk (Form.ofNat 2) (Form.ofNat 1))  -- false


  /- Define an interpretation of a formula as Prop -/
  def interp (v : Var → Prop) (φ : Form) : Prop :=
    match φ with
    | Form.false => False
    | Form.true => True
    | Form.mk a b => (interp v a) → (interp v b)
    | Form.ofNat i => (v i)

  def test_prop: (v: Var) → Prop :=  -- для теста
      λ v => match (test_var v) with
      | false => False
      | true => True

  #eval test_var 1
  #eval test_var 2


  -- #eval (interp test_prop (Form.mk (Form.ofNat 1) (Form.ofNat 0)))  -- true
  -- #eval (interp test_prop (Form.mk (Form.ofNat 2) (Form.ofNat 1)))  -- false


  theorem interp_eval (v : Var → Bool) (φ : Form) :
    interp (fun j => v j = true) φ ↔ eval v φ = true := by induction φ with
  | false => simp [interp, eval]
  | true => simp [interp, eval]
  | ofNat i => simp [interp, eval]
  | mk a b ha hb =>   simp only [interp, eval]
                      rw [ha, hb]
                      cases h : eval v a <;> cases h2 : eval v b <;> simp

  /- If every interpretation of a formula is provable,
    than formula is tautological -/
  theorem correct (φ : Form) :
    (∀ (v : Var → Prop), interp v φ) →
    (∀ (v : Var → Bool), eval v φ = true) := by
    intro f
    intro f2
    match φ with
    | Form.false => apply False.elim (f (λ _ ↦ True))
    | Form.true => rfl
    | Form.ofNat i => exact f (λ j ↦ (f2 j = true))
    | Form.mk fst snd =>
        exact (interp_eval f2 (Form.mk fst snd)).mp
          (f (fun j => f2 j = true))

        -- change ((eval f2 fst).not || eval f2 snd) = true
        -- cases h: eval f2 fst with
        -- | false =>simp
        -- | true => cases h2: eval f2 snd with
        --           | false =>
        --                     apply (interp_eval f2 φ).mp
        --                     assume
        --           | true => simp

  #print axioms correct





  /- Prove the other direction in classical logic -/
  theorem complete
    (φ : Form)
    (decide : Prop → Bool)
    (h : ∀ p : Prop, p ↔ decide p = true) :
      (∀ (v : Var → Bool), eval v φ = true) →
      (∀ (v : Var → Prop), interp v φ) := by
        intro st
        intro vtp
        have h_eval := (interp_eval (λ t => decide (vtp t)) φ).mpr (st (λ t => decide (vtp t)))
        simp only [← h] at h_eval
        assumption

end hw
