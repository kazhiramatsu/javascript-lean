import Test262RegExpContextPattern

/-! The admitted receiver is a newly created literal. test must
perform a second lookup of exec on the same object after ToString.
The dispatch path requires that lookup to denote the true intrinsic.
No user accessors or overrides are admitted here. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpContext
open Objects
open Values (Text Datum)
open RegExpCursor (Method)
open RegExpLiteral (Call)
open RegExpMatch (Lookup)
open RegExpSteps (ops)
open StringScripts (World State)
open RegExpCore (AnswerId)
open Objects.RegExpContext (Rule)

def inspectExec (i : ObjectId) (h : World) : Method → Bool
  | .exec => true
  | .test => (Method.exec.lookup i).check h

def CheckedExec (i : ObjectId) (h : World) : Method → Prop
  | .exec => True
  | .test => (Method.exec.lookup i).Read h

def invoke (p : Rule) (i : ObjectId) (m : Method) (v : Datum) (h : World) := do
  if (m.lookup i).check h then
    let (.normal s,t) ← Strings.toText ops.strings h (.primitive v) | none
    if inspectExec i t m then Objects.RegExpContext.run ops p t i s else none
  else none

structure Invoked (p : Rule) (i : ObjectId) (m : Method) (v : Datum) (h : World)
    (result : Outcome State AnswerId) : Prop where
  lookup : (m.lookup i).Read h
  entered : ∃ s t, Strings.Coerced ops.strings h (.primitive v) .string ops.strings.codec.asText
    (.normal s,t) ∧ CheckedExec i t m ∧ Objects.RegExpContext.Executed ops p t i s result

theorem checked_exec (ok : inspectExec i h m = true) : CheckedExec i h m := by
  cases m with
  | exec => trivial
  | test => exact Lookup.read ok

theorem invoked (ok : invoke p i m v h = some result) : Invoked p i m v h result := by
  unfold invoke at ok
  split at ok
  next method =>
    obtain ⟨⟨converted,t⟩,coercion,done⟩ := Assign.bind_some_iff.mp ok
    cases converted with
    | typeError | throwValue => cases done
    | normal s =>
      dsimp only at done
      split at done
      next lookup =>
        exact ⟨Lookup.read method,s,t,Strings.coerce_iff.mp coercion,checked_exec lookup,
          Objects.RegExpContext.run_iff.mp done⟩
      next => cases done
  next => cases ok

def project : Method → AnswerId → Objects.Value
  | .exec,a => RegExpUnit.external a
  | .test,a => .primitive (.flag a.isSome)

theorem equivalent (a : AnswerId) :
    project .test a = .primitive (.flag (decide (project .exec a ≠ .primitive .null))) := by
  cases a <;> rfl

end JsProof.Test262.RegExpContext
