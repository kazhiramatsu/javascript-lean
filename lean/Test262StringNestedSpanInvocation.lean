import Test262StringSplitTaggedObserve
import Test262RegExpOperand
import Test262GeneratorMetaRealm

/-! Select the callee before evaluating arguments. Keep the receiver
and the heap resulting from evaluation of the last argument. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringNestedSpan
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplitTagged (substring mathId num text builtinMath ops)
open StringSplitOrder (Methods)


def selectMethod (h : World) (r : Objects.Value) : Option World := do
  let (.normal f,t) ← StringCalls.lookup h r substring | none
  guard (decide (f = substring.value))
  return t

theorem selected (ok : selectMethod h r = some t) :
    StringCalls.Lookup h substring r t := by
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next f t' =>
    obtain ⟨_,eq,done⟩ := Assign.bind_some_iff.mp rest
    have ok := of_decide_eq_true (GeneratorMeta.guarded eq)
    subst f
    cases done
    exact StringCalls.looked read
  next => cases rest

def invoke (ms : Methods) (h : World) (r a b : Objects.Value) : Option (Text × World) := do
  let tr ← (substring.plan r [a,b]).run (ops ms) h
  let .normal (.text s) := tr.result | none
  return (s,tr.heap)

def Invoked (ms : Methods) (h : World) (r a b : Objects.Value) (s : Text) (t : World) :=
  ∃ es, Strings.Executes (ops ms) h (substring.plan r [a,b]) ⟨.normal (.text s),t,es⟩

theorem invoked (ok : invoke ms h r a b = some (s,t)) : Invoked ms h r a b s t := by
  obtain ⟨⟨c,u,es⟩,ran,done⟩ := Assign.bind_some_iff.mp ok
  change (match c with | .normal (.text y) => some (y,u) | _ => none) = _ at done
  split at done
  next y eq =>
    cases done
    exact ⟨es,Strings.run_iff.mp ran⟩
  next => cases done

end JsProof.Test262.StringNestedSpan
