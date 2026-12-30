import Test262StringNestedSpanRead

/-! Separate member evaluation from calls so an argument may
invoke a different method between them. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringSpanCalls
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplitTagged (num text)
open StringCalls (Method)
open StringSplitOrder (ops)
open StringSplitOrder (Methods)




def selectMethod (m : Method) (h : World) (r : Objects.Value) : Option World := do
  let (.normal f,t) ← StringCalls.lookup h r m | none
  guard (decide (f = m.value))
  return t

theorem selected (ok : selectMethod m h r = some t) :
    StringCalls.Lookup h m r t := by
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next f t' =>
    obtain ⟨_,eq,done⟩ := Assign.bind_some_iff.mp rest
    have ok := of_decide_eq_true (GeneratorMeta.guarded eq)
    subst f
    cases done
    exact StringCalls.looked read
  next => cases rest


def invoke (m : Method) (ms : Methods) (h : World) (r : Objects.Value)
    (args : List Objects.Value) : Option (Datum × World) := do
  let tr ← (m.plan r args).run (ops ms) h
  let .normal d := tr.result | none
  return (d,tr.heap)

def Invoked (m : Method) (ms : Methods) (h : World) (r : Objects.Value)
    (args : List Objects.Value) (d : Datum) (t : World) :=
  ∃ es, Strings.Executes (ops ms) h (m.plan r args) ⟨.normal d,t,es⟩

theorem invoked (ok : invoke m ms h r args = some (d,t)) :
    Invoked m ms h r args d t := by
  obtain ⟨⟨c,u,es⟩,ran,done⟩ := Assign.bind_some_iff.mp ok
  change (match c with | .normal v => some (v,u) | _ => none) = _ at done
  split at done
  next => cases done; exact ⟨es,Strings.run_iff.mp ran⟩
  next => cases done

end JsProof.Test262.StringSpanCalls
