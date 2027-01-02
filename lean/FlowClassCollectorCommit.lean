import FlowClassCollectorInvoke

/-! After an append the log length equals the incremented observer, and the distinct lastIndex slot has not been overwritten. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCollect.CollectionFlow
open Objects
open Objects.Assign (indexKey lengthKey)
open Objects.RegExpExec (lastKey)
open Objects.PostTest (Action)
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence)
open RegExpMatchOrder (Log cursor advance Recorded)
open RegExpCursor (Invoked argument)
open RegExpSteps (ops)
open StringScripts (World)
variable {h t u : World} {p : Program} {q : Loop} {l : Log} {i n j atPos : Nat}
  {a : Action Exit} {why : Exit} {b : Option Nat} {s : Text}

theorem advanced (known : Layout q h n)
    (recorded : Recorded q.log h s t) :
    Layout q t n ∧ cursor t = cursor h + 1 ∧ RegExpMatchOrder.record q.log h s = some t := by
  obtain ⟨o,p,node,pushed,rfl⟩ := recorded.write
  obtain ⟨o',read,length⟩ := known.length
  have eq := Option.some.inj (read.symm.trans node)
  subst o'
  refine ⟨⟨known.separate,known.last.update known.separate.symm p,?_,pushed.safe,known.within⟩,
    recorded.length,?_⟩
  · obtain ⟨before,_,_,actual⟩ := pushed.write
    exact ⟨p,Heap.node_setNode node p,by rw [actual,Arrays.withLength,Object.own_put];rfl⟩
  · rw [RegExpMatchOrder.record,ite_eq_left (RegExpMatch.AccessFlow.checked.mpr recorded.method),
      node]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [(Flow.CallbackPush.canonical length).mpr pushed]
    rfl

theorem canonical_append (known : Layout q h n)
    (event : Appended q.log h i t) :
    Layout q t n ∧ cursor t = cursor h + 1 ∧ append q.log h i = some t := by
  obtain ⟨s,read,pushed⟩ := event.effect
  obtain ⟨layout,count,write⟩ := advanced known pushed
  refine ⟨layout,count,?_⟩
  rw [append,ite_eq_left (RegExpMatch.AccessFlow.checked.mpr event.method),
    StringMutation.read_iff.mpr read]
  exact write

end JsProof.Test262.RegExpCollect.CollectionFlow
