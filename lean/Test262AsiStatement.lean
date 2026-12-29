import Test262AsiReadExpr

/-!
Variable declarations and the two for-header separators use different
termination rules. Labels are checked against enclosing iteration
statements. The fresh Script environment has no inherited bindings
for the names of this fragment.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Asi
open Values
open JsProof.Test262.Runtime (Token Lexeme)

abbrev Bindings := List (String × Option Expr)

inductive Initial where
  | empty | expr (e : Expr) | vars (xs : Bindings)
  deriving Lean.ToExpr

structure Header where
  start : Initial
  test : Option Expr
  next : Option Expr
  deriving Lean.ToExpr

inductive Stmt where
  | empty
  | expr (e : Expr) (stop : End)
  | vars (xs : Bindings) (stop : End)
  | sequence (first rest : Stmt)
  | choose (test : Expr) (yes no : Stmt)
  | jump (again : Bool) (name : Option String) (stop : End)
  | loop (label : Option String) (header : Header) (body : Stmt)
  | after (body : Stmt) (test : Expr) (stop : End)
  | failure (message : Text) (stop : End)
  | assertSame (expr expected : Expr) (stop : End)
  | missing (localName unbound : String) (first second last : End)
  deriving Lean.ToExpr

def Initial.names : Initial → List String
  | .vars xs => xs.map Prod.fst
  | _ => []

def Stmt.names : Stmt → List String
  | .vars xs _ => xs.map Prod.fst
  | .sequence a b | .choose _ a b => a.names ++ b.names
  | .loop _ h body => h.start.names ++ body.names
  | .after body .. => body.names
  | _ => []

def initial (p : Stmt) : Scope := p.names.map (fun x => (x,.undef))

theorem hoisted {p : Stmt} {x : String} (declared : x ∈ p.names) :
    get x (initial p) = some .undef := by
  unfold initial
  generalize p.names = names at *
  induction names with
  | nil => cases declared
  | cons y rest ih =>
    simp only [List.map,get]
    split
    · rfl
    · next different => exact ih ((List.mem_cons.mp declared).resolve_left different)

structure Control where
  iteration : Bool := false
  labels : List String := []

def Control.loop (c : Control) (label : Option String) : Control :=
  ⟨true,label.toList ++ c.labels⟩

def Control.valid (c : Control) (target : Option String) : Bool :=
  c.iteration && target.all c.labels.contains

namespace Read

def bindings : Nat → Reader (Bindings × Context)
  | 0,_ => none
  | fuel+1,ts => do
    let (x,t) ← binding ts
    let (init,t) ← if let some u := take [.eq] t then do
        let (e,v) ← expression u
        pure (some e,v)
      else pure (none,t)
    if let some u := take [.comma] t then
      let ((xs,c),v) ← bindings fuel u
      return (((x,init)::xs,c),v)
    return (([(x,init)],if init.isSome then .expression else .uninitialized),t)

def start : Reader Initial := fun ts => do
  if let some t := take [.semi] ts then return (.empty,t)
  if let some t := take [.word "var"] ts then
    let ((xs,_),t) ← bindings 8 t
    return (.vars xs,(← finish .mandatory t).2)
  let (e,t) ← expression ts
  return (.expr e,(← finish .mandatory t).2)

def clause (stop : Lexeme) : Reader (Option Expr) := fun ts => do
  if let some t := take [stop] ts then return (none,t)
  let (e,t) ← expression ts
  return (some e,← take [stop] t)

def header : Reader Header := fun ts => do
  let (init,t) ← start (← take [.lp] ts)
  let (test,t) ← clause .semi t
  let (next,t) ← clause .rp t
  return (⟨init,test,next⟩,t)

def jump (c : Control) (again : Bool) : Reader Stmt := fun ts => do
  let (name,t) ← if ts.head?.any Token.line then pure (none,ts)
    else if let some (key,rest) := label ts then pure (some key,rest)
    else pure (none,ts)
  guard (c.valid name)
  let (stop,t) ← finish .restricted t
  return (.jump again name stop,t)

def expectReference : Reader Stmt := fun ts => do
  let (x,t) ← binding (← take [.word "throws",.lp,.word "ReferenceError",.comma,
    .word "function",.lp,.rp,.lc,.word "var"] ts)
  let (one,t) ← finish .uninitialized t
  let (y,t) ← binding t
  let (two,t) ← finish .expression t
  let (last,t) ← finish .expression (← take [.rc,.rp] t)
  return (.missing x y one two last,t)

def assertion : Reader Stmt := fun ts => do
  if let some t := take [.word "sameValue",.lp] ts then
    let (e,t) ← expression t
    let (v,t) ← expression (← take [.comma] t)
    let (stop,t) ← finish .expression (← take [.rp] t)
    return (.assertSame e v stop,t)
  expectReference ts

def failure : Reader Stmt := fun ts => do
  guard (!ts.head?.any Token.line)
  let ⟨.str message,_⟩::t ← take [.word "new",.word "Test262Error",.lp] ts | none
  let (stop,t) ← finish .expression (← take [.rp] t)
  return (.failure message stop,t)

end Read

end JsProof.Test262.Asi
