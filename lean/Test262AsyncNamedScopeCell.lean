import Test262AsyncPromise
import Test262AsyncFromSyncSyntax

/-!
ECMA-262 (2025) §§9.1.1.1.5, 15.2, 15.5, 15.6, 15.8 and 19.2.1.1. Named expression closure creation initializes the local name with the function itself in an immutable non-strict binding. A strict reference controls failure when the binding's strict flag is false.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncNamedScope
/-- Projection of initialized declarative records to the one queried
name. A missing entry continues outwards. A completely missing name is
unsupported rather than an implicit write to a global object. -/
structure Cell (α : Type) where
  value : α
  writable : Bool
  strictBinding : Bool
  deriving Repr, DecidableEq

abbrev Environment (α : Type) := List (Option (Cell α))

def get : Environment α → Option α
  | [] => none
  | none :: tail => get tail
  | some c :: _ => some c.value

inductive Effect where
  | ignored | changed | typeError
  deriving Lean.ToExpr, DecidableEq

def assign (strict : Bool) (rhs : α) : Environment α → Option (Effect × Environment α)
  | [] => none
  | none :: tail => do
    let (effect,rest) ← assign strict rhs tail
    return (effect,none :: rest)
  | some c :: tail =>
    if c.writable then some (.changed,some { c with value := rhs } :: tail)
    else some (if c.strictBinding || strict then .typeError else .ignored,some c :: tail)

inductive Site where
  | direct | arrow | directEval
  deriving Lean.ToExpr, DecidableEq

/-- The body never declares a binding for the name. Both nested forms
add lexical frames that are empty for this lookup. The arrow has no
parameters and direct eval contains a single simple assignment.
Consecutive empty frames are observationally equivalent here. -/
def descend (site : Site) (e : Environment α) : Environment α :=
  match site with
  | .direct => none :: e
  | .arrow => none :: none :: e
  | .directEval => none :: none :: none :: e

def named (site : Site) (self : α) (outside : Environment α) : Environment α :=
  descend site (some ⟨self,false,false⟩ :: outside)

def expected (strict : Bool) : Effect := if strict then .typeError else .ignored

theorem get_name (site : Site) (self : α) (outside : Environment α) :
    get (named site self outside) = some self := by
  cases site <;> rfl

theorem immutable (strict : Bool) (site : Site) (self rhs : α) (outside : Environment α) :
    assign strict rhs (named site self outside) =
      some (expected strict,named site self outside) := by
  cases strict <;> cases site <;> rfl

/-- Contrast with a strict immutable binding such as a lexical const.
Its own strictness requires a TypeError even in sloppy surrounding code. -/
theorem strict_binding (strict : Bool) (self rhs : α) (outside : Environment α) :
    assign strict rhs (some ⟨self,false,true⟩ :: outside) =
      some (.typeError,some ⟨self,false,true⟩ :: outside) := by
  cases strict <;> rfl

theorem writable (strict : Bool) (self rhs : α) (outside : Environment α) :
    assign strict rhs (some ⟨self,true,false⟩ :: outside) =
      some (.changed,some ⟨rhs,true,false⟩ :: outside) := rfl

inductive Exit (α : Type) where
  | returned (value : α) | threwTypeError
  deriving DecidableEq

def invoke (strict : Bool) (site : Site) (self rhs : α) (outside : Environment α)
    (previous : Nat) : Option (Nat × Exit α) := do
  let calls := previous+1
  let (effect,after) ← assign strict rhs (named site self outside)
  match effect with
  | .typeError => pure (calls,.threwTypeError)
  | _ =>
    let v ← get after
    pure (calls,.returned v)

/-- The exact count proof quantifies over all counters in the abstract
machine. The Test262 scripts initialize to 0, so their one increment
is exactly representable as an ECMAScript Number. -/
theorem invoke_exact (strict : Bool) (site : Site) (self rhs : α)
    (outside : Environment α) (previous : Nat) :
    invoke strict site self rhs outside previous =
      some (previous+1,if strict then .threwTypeError else .returned self) := by
  rw [invoke,immutable]
  cases strict <;> cases site <;> rfl

inductive Data where
  | self | one
  deriving DecidableEq, Lean.ToExpr

abbrev Report := Nat × Exit Data

def perform (strict : Bool) (site : Site) : Option Report :=
  invoke strict site .self .one [] 0

theorem perform_eq (strict : Bool) (site : Site) :
    perform strict site = some (1,if strict then .threwTypeError else .returned .self) :=
  invoke_exact strict site Data.self Data.one [] 0

structure Program where
  asynchronous : Bool
  generator : Bool
  site : Site
  catchError : Bool
  deriving Lean.ToExpr

end JsProof.Test262.AsyncNamedScope
