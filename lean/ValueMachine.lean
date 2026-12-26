import ValueLogic

/- A machine for the pure value fragment. The left operand is evaluated
   before deciding whether to evaluate or discard the right operand.
   A suspended property lookup never becomes a JavaScript value. -/
set_option backward.match.sparseCases false

namespace JsProof.Values

inductive Frame (A : Type) where
  | neg
  | logical (op : Logical) (right : Tree A)
  | branch (yes no : Tree A)

inductive State (A V : Type) where
  | visit (tree : Tree A) (stack : List (Frame A))
  | resume (out : Output V) (stack : List (Frame A))

variable {A V : Type} {s : Interpreter A V} {x y z : State A V}

inductive Step (s : Interpreter A V) : State A V → State A V → Prop where
  | leaf : Step s (.visit (.leaf a) k) (.resume (s.read a) k)
  | neg : Step s (.visit (.neg e) k) (.visit e (.neg :: k))
  | bin : Step s (.visit (.bin op a b) k) (.visit a (.logical op b :: k))
  | cond : Step s (.visit (.cond c a b) k) (.visit c (.branch a b :: k))
  | invert : Step s (.resume v (.neg :: k)) (.resume (v.invert s.boolean) k)
  | skip : op.takesRight v = false →
      Step s (.resume v (.logical op b :: k)) (.resume v k)
  | take : op.takesRight v = true →
      Step s (.resume v (.logical op b :: k)) (.visit b k)
  | yes : v.test = some true →
      Step s (.resume v (.branch a b :: k)) (.visit a k)
  | no : v.test = some false →
      Step s (.resume v (.branch a b :: k)) (.visit b k)
  | abrupt : v.test = none →
      Step s (.resume v (.branch a b :: k)) (.resume v k)

def tick (s : Interpreter A V) : State A V → Option (State A V)
  | .visit (.leaf a) k => some (.resume (s.read a) k)
  | .visit (.neg e) k => some (.visit e (.neg :: k))
  | .visit (.bin op a b) k => some (.visit a (.logical op b :: k))
  | .visit (.cond c a b) k => some (.visit c (.branch a b :: k))
  | .resume _ [] => none
  | .resume v (.neg :: k) => some (.resume (v.invert s.boolean) k)
  | .resume v (.logical op b :: k) =>
    some (if op.takesRight v then .visit b k else .resume v k)
  | .resume v (.branch a b :: k) => match v.test with
    | none => some (.resume v k)
    | some t => some (.visit (if t then a else b) k)

theorem tick_iff : Step s x y ↔ tick s x = some y := by
  constructor
  · intro h
    cases h <;> simp_all only [tick, ite_true, Bool.false_eq_true, ite_false]
  · intro h
    cases x with
    | visit e k =>
      cases e <;> simp only [tick, Option.some.injEq] at h <;> subst y
      · exact .leaf
      · exact .neg
      · exact .bin
      · exact .cond
    | resume v k =>
      cases k with
      | nil => cases h
      | cons fr k =>
        cases fr with
        | neg => cases h; exact .invert
        | logical op b =>
          cases hr : op.takesRight v <;> simp only [tick, hr, Bool.false_eq_true, ite_true, ite_false,
            Option.some.injEq] at h <;> subst y
          · exact .skip hr
          · exact .take hr
        | branch a b =>
          cases hv : v.test with
          | none =>
            simp only [tick, hv, Option.some.injEq] at h
            subst y
            exact .abrupt hv
          | some t =>
            cases t <;> simp only [tick, hv, Bool.false_eq_true, ite_true, ite_false,
              Option.some.injEq] at h <;> subst y
            · exact .no hv
            · exact .yes hv

theorem deterministic (a : Step s x y) (b : Step s x z) : y = z :=
  Option.some.inj ((tick_iff.mp a).symm.trans (tick_iff.mp b))

-- The index is an upper bound, so a short circuit can leave steps unused.
inductive Within (s : Interpreter A V) : Nat → State A V → State A V → Prop where
  | refl : Within s n first first
  | more : Step s first second → Within s n second last → Within s (n+1) first last

variable {m n : Nat}

theorem Within.pad (h : Within s n x y) (m : Nat) : Within s (n + m) x y := by
  induction h with
  | refl => exact .refl
  | more a _ ih => rw [Nat.succ_add]; exact .more a ih

theorem Within.chain (a : Within s n x y) (b : Within s m y z) : Within s (n + m) x z := by
  induction a with
  | refl => rw [Nat.add_comm]; exact b.pad _
  | more h _ ih => rw [Nat.succ_add]; exact .more h (ih b)

def Tree.bound : Tree A → Nat
  | .leaf _ => 1
  | .neg e => e.bound + 1 + 1
  | .bin _ a b => a.bound + (b.bound + 1) + 1
  | .cond c a b => c.bound + ((a.bound + b.bound) + 1) + 1

theorem evaluate (s : Interpreter A V) (e : Tree A) (k : List (Frame A)) :
    Within s e.bound (.visit e k) (.resume (s.eval e) k) := by
  induction e generalizing k with
  | leaf a => exact .more .leaf .refl
  | neg e ih => exact .more .neg ((ih _).chain (.more .invert .refl))
  | bin op a b left right =>
    refine .more .bin ((left _).chain ?_)
    simp only [Interpreter.eval]
    cases h : op.takesRight (s.eval a) with
    | false => exact .more (.skip h) .refl
    | true => exact .more (.take h) (right k)
  | cond c a b test yes no =>
    refine .more .cond ((test _).chain ?_)
    simp only [Interpreter.eval]
    cases h : (s.eval c).test with
    | none => exact .more (.abrupt h) .refl
    | some t =>
      cases t with
      | true => exact .more (.yes h) ((yes k).pad _)
      | false =>
        rw [Nat.add_comm a.bound b.bound]
        exact .more (.no h) ((no k).pad _)

def finish : State A V → Option (Output V)
  | .resume out [] => some out
  | _ => none

def drive (s : Interpreter A V) : Nat → State A V → Option (Output V)
  | 0, st => finish st
  | n + 1, st => match tick s st with
    | none => finish st
    | some next => drive s n next

theorem within_iff {o : Output V} :
    Within s n x (.resume o []) ↔ drive s n x = some o := by
  induction n generalizing x with
  | zero =>
    constructor
    · intro h; cases h; rfl
    · intro h
      cases x with
      | visit => cases h
      | resume v k =>
        cases k with
        | nil => cases h; exact .refl
        | cons => cases h
  | succ n ih =>
    constructor
    · intro h
      cases h with
      | refl => rfl
      | more step tail =>
        rw [drive, tick_iff.mp step]
        exact ih.mp tail
    · intro h
      rw [drive] at h
      cases step : tick s x with
      | some next =>
        rw [step] at h
        exact .more (tick_iff.mpr step) (ih.mpr h)
      | none =>
        rw [step] at h
        cases x with
        | visit => cases h
        | resume v k =>
          cases k with
          | nil => cases h; exact .refl
          | cons => cases h

def Exec (s : Interpreter A V) (e : Tree A) (out : Output V) :=
  ∃ n, Within s n (.visit e []) (.resume out [])

theorem exec_iff {e : Tree A} {o : Output V} : Exec s e o ↔ s.eval e = o := by
  constructor
  · rintro ⟨n, run⟩
    have a := within_iff.mp ((evaluate s e []).pad n)
    have b := within_iff.mp (run.pad e.bound)
    rw [Nat.add_comm] at b
    exact Option.some.inj (a.symm.trans b)
  · rintro rfl
    exact ⟨_, evaluate s e []⟩

theorem terminates (s : Interpreter A V) (e : Tree A) (n : Nat) :
    drive s (e.bound + n) (.visit e []) = some (s.eval e) :=
  within_iff.mp ((evaluate s e []).pad n)

end JsProof.Values
