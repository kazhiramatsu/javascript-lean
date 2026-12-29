import Test262AsiStatement

/-!
The Script fragment records why a return stopped, even if the
following text is unreachable. A property write can only target the
sole formal parameter. Function bodies have no local declarations,
direct eval, this, arguments, labels, or directives.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Asi
open Values
open JsProof.Test262.Runtime (Token Lexeme)

namespace Call

inductive Term where
  | undef
  | num (n : Nat)
  | name (s : String)
  | typ (x : String)
  | text (s : Text)
  | field (base : Term) (key : String)
  | empty
  | constructed
  | record (key : String) (value : Term)
  | lambda (self formal : Option String) (write : Option (String × Nat × End))
      (result : Option Term) (stop : End) (dead : Option (Term × End))
  | invoke (head : Term) (arg : Option Term)
  | arithmetic (times : Bool) (left right : Term)
  deriving Lean.ToExpr

inductive Line where
  | define (name : String) (body : Term)
  | vars (items : List (String × Term)) (stop : End)
  | assign (name : String) (value : Term) (stop : End)
  | expr (value : Term) (stop : End)
  | compare (actual expected : Term) (message : Text) (stop : End)
  deriving Lean.ToExpr

abbrev Script := List Line

namespace Read
open Asi.Read (take failure)

def name : Reader String
  | ⟨.word x,_⟩::t =>
    if ["a","b","c","d","e","x","result","t","o","test","f","f1","f2"].contains x
    then some (x,t) else none
  | _ => none

abbrev Sub := Nat → Reader Term

/-- Unreachable suffixes are still ExpressionStatements. Block and
    declaration starts are outside this restricted function grammar. -/
def trailing (sub : Sub) : Reader Term
  | ⟨.lc,_⟩::_ | ⟨.word "function",_⟩::_ => none
  | t => sub 0 t

/-- `return` without an operand may leave an unreachable expression.
    We still have to parse the latter, including its closing boundary. -/
def afterReturn (sub : Sub) (ts : Tokens) :
    Option (Option Term × End × Option (Term × End) × Tokens) := do
  if let some (r,t) := finish .restricted ts then
    if let some u := take [.rc] t then
      return (none,r,none,u)
    let (e,t) ← trailing sub t
    let (stop,t) ← finish .expression t
    return (none,r,some (e,stop),← take [.rc] t)
  let (e,t) ← sub 0 ts
  let (r,t) ← finish .expression t
  return (some e,r,none,← take [.rc] t)

theorem separated {sub k tail e stop dead rest}
    (ok : afterReturn sub (⟨k,true⟩::tail) = some (e,stop,dead,rest)) :
    e = none := by
  have next : ∃ r t, finish .restricted (⟨k,true⟩::tail) = some (r,t) := by
    cases k <;> exact ⟨_,_,rfl⟩
  obtain ⟨r,t,h⟩ := next
  unfold afterReturn at ok
  rw [h] at ok
  dsimp only at ok
  cases u : take [.rc] t with
  | some v => rw [u] at ok; cases ok; rfl
  | none =>
    rw [u] at ok
    dsimp only at ok
    cases first : trailing sub t with
    | none => rw [first] at ok; cases ok
    | some pair =>
      obtain ⟨a,u⟩ := pair
      rw [first] at ok
      dsimp only [Option.bind_eq_bind,Option.bind] at ok
      cases second : finish .expression u with
      | none => rw [second] at ok; cases ok
      | some pair =>
        obtain ⟨s,v⟩ := pair
        rw [second] at ok
        dsimp only [Option.bind_eq_bind,Option.bind] at ok
        cases last : take [.rc] v <;> rw [last] at ok <;> cases ok
        rfl

def write : Reader (String × Nat × End)
  | ⟨.word x,_⟩::⟨.dot,_⟩::⟨.word "x",_⟩::⟨.eq,_⟩::⟨.number n,_⟩::t => do
    let (stop,t) ← finish .expression t
    return ((x,n,stop),t)
  | _ => none

def fn (sub : Sub) (self : Option String) (ts : Tokens) : Option (Term × Tokens) := do
  let t ← take [.lp] ts
  let (formal,t) := match name t with
    | none => (none,t)
    | some (x,u) => (some x,u)
  let t ← take [.rp,.lc] t
  let (store,t) := match write t with
    | none => (none,t)
    | some (w,u) => (some w,u)
  if let some (x,_,_) := store then guard (some x == formal)
  let (result,r,dead,u) ← afterReturn sub (← take [.word "return"] t)
  return (.lambda self formal store result r dead,u)

end Read

end Call

end JsProof.Test262.Asi
