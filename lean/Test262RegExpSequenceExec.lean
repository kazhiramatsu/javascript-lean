import Test262RegExpPatternDynamic
import Test262RegExpSequenceArray

/-! A fresh literal calls its inherited exec, evaluates a string
operand and uses only the regexp slot built from the parsed source.
The expected array is absent from every input to this operation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSequence
open Objects
open Values (Text)
open StringScripts (World)
open RegExpTemplate (initial)
open RegExpPatternSource (Source enter entered Entered slots branded)
open RegExpContext (invoke invoked Invoked)
open TopLevel (Env)

structure Query where
  pattern : Source
  arg : Expr
  deriving Lean.ToExpr

def call (e : Env) (q : Query) : Option (ObjectId × World) := do
  let (x,p,h) ← enter q.pattern initial
  let s ← q.arg.eval e
  let (.normal (some i),u) ← invoke p x.id .exec (.text s) h | none
  return (i,u)

def Called (e : Env) (q : Query) (i : ObjectId) (u : World) :=
  ∃ x p h s, Entered q.pattern initial x p h ∧ slots x p x.id = some p ∧
    (RegExpCursor.Method.exec.lookup x.id).Read h ∧ ReadExpr e q.arg s ∧
    Invoked p x.id .exec (.text s) h (.normal (some i),u)

theorem called (ok : call e q = some (i,u)) : Called e q i u := by
  obtain ⟨⟨x,p,h⟩,made,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨s,read,rest⟩ := Assign.bind_some_iff.mp more
  obtain ⟨answer,ran,last⟩ := Assign.bind_some_iff.mp rest
  split at last
  next =>
    cases last
    exact ⟨x,p,h,s,entered made,(branded x p).1,(invoked ran).lookup,read_expr read,invoked ran⟩
  next => cases last

end JsProof.Test262.RegExpSequence
