import Test262JSONRawValue

/-! Error observations for the closed validation fragment. Template
spelling surrounds each individual loop value with the two literal
pieces read from the script. An ordinary success cannot satisfy a
throw observation, even when its source is the empty string token. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONRaw
open Values (Text checked_all)

inductive Expected where
  | syntaxError
  | typeError
  deriving Repr, Lean.ToExpr

def Expected.reason : Expected → Result
  | .syntaxError => .syntaxError
  | .typeError => .typeError

def agrees (a : Argument) (goal : Expected) : Bool :=
  match invoke initial a,goal with
  | some .syntaxError,.syntaxError | some .typeError,.typeError => true
  | _,_ => false

theorem agrees_call {a goal} (ok : agrees a goal = true) :
    Called initial a goal.reason := by
  unfold agrees at ok
  cases got : invoke initial a with
  | none => rw [got] at ok; cases ok
  | some result =>
    rw [got] at ok
    cases goal <;> cases result <;> cases ok <;> exact called got

structure Pattern where
  left : Text
  right : Text
  expected : Expected
  deriving Repr, Lean.ToExpr

def Pattern.fill (p : Pattern) (xs : Text) : Argument :=
  .plain (.text (p.left ++ xs ++ p.right))

inductive Statement where
  | rejects (a : Argument) (goal : Expected)
  | loop (values : List Text) (tests : List Pattern)
  deriving Repr, Lean.ToExpr

abbrev Program := List Statement

def good : Statement → Bool
  | .rejects a goal => agrees a goal
  | .loop values tests => values.all fun xs => tests.all fun p => agrees (p.fill xs) p.expected

def Holds : Statement → Prop
  | .rejects a goal => Called initial a goal.reason
  | .loop values tests => ∀ xs ∈ values, ∀ p ∈ tests, Called initial (p.fill xs) p.expected.reason

theorem holds {s} (ok : good s = true) : Holds s := by
  cases s with
  | rejects => exact agrees_call ok
  | loop values tests =>
    rw [good] at ok
    intro xs present p test
    have hit := (checked_all _ values).mp ok xs present
    exact agrees_call ((checked_all _ tests).mp hit p test)

def check (p : Program) := p.all good
def Verified (p : Program) := ∀ s ∈ p, Holds s

theorem verified {p} (ok : check p = true) : Verified p :=
  fun s mem => holds ((checked_all good p).mp ok s mem)

end JsProof.Test262.JSONRaw
