import Test262RegExpFoldEdgeReader

/-! Get test, coerce its argument, then resolve inherited exec. Only
the normal allocated-array or null case can satisfy an assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpFoldEdge
open Objects
open Values (Text)
open Objects.RegExpFold (Enclosure)
open TypedArrayBrands (Tokens Reader)
open RegExpCursor (Method)
open RegExpSteps (ops)
open RegExpMatch (Lookup)
open StringScripts (World State)
open RegExpCore (AnswerId)
open Objects.RegExpFold (Rule runEdge RanEdge runEdge_iff)
open RegExpContext (inspectExec CheckedExec checked_exec)

def invoke (p : Rule) (b : Enclosure) (i : ObjectId) (subject : Text) (h : World) := do
  if (Method.test.lookup i).check h then
    let (.normal s,t) ← Strings.toText ops.strings h (.primitive (.text subject)) | none
    if inspectExec i t .test then runEdge ops p b t i s else none
  else none

structure Invoked (p : Rule) (b : Enclosure) (i : ObjectId) (subject : Text)
    (h : World) (result : Outcome State AnswerId) : Prop where
  lookup : (Method.test.lookup i).Read h
  entered : ∃ s t, Strings.Coerced ops.strings h (.primitive (.text subject)) .string
      ops.strings.codec.asText (.normal s,t) ∧ CheckedExec i t .test ∧
    RanEdge ops p b t i s result

theorem invoked (ok : invoke p b i subject h = some result) : Invoked p b i subject h result := by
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
          runEdge_iff.mp done⟩
      next => cases done
  next => cases ok

end JsProof.Test262.RegExpFoldEdge
