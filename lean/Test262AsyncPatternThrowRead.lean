import Test262AsyncPatternThrowSyntax

/-! The observer is a synchronous assert.throws. No async next call or
    promise handler is accepted. An optional call to next after the
    assertion targets the inner synchronous generator, checked separately. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncPatternThrow
open Destructuring (Pattern Test)
open Destructuring.Read (setup parameters take argument errorStart finish)

def formOf (head : AsyncBinding.Head) : Option Form := do
  let f := head.fn
  match f.site with
  | .fn .generator =>
    guard (f.owner = "f" ∧ f.member = none)
    if f.trailingSemi then
      return .expression head.inner
    guard head.inner.isNone
    return .declaration
  | .objectMethod true "obj" "method" =>
    guard (f.owner = "obj" ∧ f.member = some "method")
    return .objectMethod
  | .classMethod stat false true =>
    guard (f.owner = "C" ∧ f.member = some "method")
    return .classMethod f.trailingSemi stat
  | _ => none

def extract (f : Form) (ts : Tokens) : Option Tokens := do
  let .classMethod _ stat := f | return ts
  let ts ← take [.word "var",.word "method",.eq,.word "C",.dot] ts
  let ts ← if stat then some ts else take [.word "prototype",.dot] ts
  take [.word "method",.semi] ts

def called : Form → Tokens → Option Tokens
  | .objectMethod => take [.word "obj",.dot,.word "method"]
  | .classMethod .. => take [.word "method"]
  | _ => take [.word "f"]

def destructured : Pattern → Bool
  | .array _ | .object _ | .fallback (.array _) _ | .fallback (.object _) _ => true
  | _ => false

def eligible : Runtime.Error → Bool
  | .test | .typeError | .reference => true
  | _ => false

def counters : List Test → Option (List Check)
  | [] => some []
  | .compare true (.read x) none (.const (.num n)) :: rest => do
    guard (n ≤ 9007199254740991)
    return (x,n) :: (← counters rest)
  | _ => none

def observations : List Test → Option (Option String × List Check)
  | .advance x :: rest => do return (some x,← counters rest)
  | xs => do return (none,← counters xs)

-- A named expression may reuse the name of an outer argument (notably
-- g in f(g)). The captured binding applies inside the parameter list
-- only. Decline references to that inner name in the consumed tokens.
def separate (blocked : List String) (before after : Tokens) : Bool :=
  (before.take (before.length - after.length)).all fun token =>
    match token.lexeme with
    | .word x => !blocked.contains x
    | _ => true

def parse (ts : Tokens) : Option Program := do
  let (init,site) ← setup (ts.length + 1) ts
  let (head,params) ← AsyncBinding.callee site
  let form ← formOf head
  guard (separate form.reserved ts site)
  let (((pat,names),[]),after) ← parameters head.fn params | none
  guard (destructured pat)
  guard (separate (form.reserved ++ head.inner.toList) params after)
  let (expected,call) ← errorStart (← extract form after)
  guard (eligible expected)
  let (actual,tail) ← argument (← called form call)
  let tests ← finish (some expected) (← take [.semi] tail)
  let (again,checks) ← observations tests
  return ⟨init,form,pat,names,actual,expected,again,checks⟩

end JsProof.Test262.AsyncPatternThrow
