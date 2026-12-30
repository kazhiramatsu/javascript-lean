import Test262IntlResolvedProbe
import ObjectKeys

/-!
A verifyProperty call on an ordinary mutable data property.
The actual test value comes from propertyHelper.js (including the
positive-number branch), never from the assertion. The next probe
runs on the state after restoration and successful deletion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlProbeRecord
open Values Objects


open IntlResolved (Tested Requests)
open Classes.WithProperties (trip trip_probe)

abbrev V := Objects.Value

def ProbeOK (v dummy : V) := GeneratorMeta.trialValue v = some dummy ∧ v ≠ dummy

def Gone (o : Object) (k : Key) (v dummy : V) :=
  ((o.put k (.fresh dummy)).put k (.fresh v)).erase k

theorem single {k : Text} {o : Object} {v dummy : V} {h : Classes.Store} {i : ObjectId}
    (node : h.node i = some o) (own : o.own (.string k) = some (.fresh v))
    (ok : ProbeOK v dummy) :
    ∃ t, Tested i h [(k,v)] t ∧
      (t.node i = some (Gone o (.string k) v dummy)) ∧
      (Gone o (.string k) v dummy).own (.string k) = none := by
  refine ⟨trip h i o (.string k) v dummy true,
    .step ok.1 ok.2 (fun call => trip_probe call node own dummy) .done,?_,?_⟩
  · exact Heap.node_setNode (Heap.node_setNode (Heap.node_setNode node _) _) _
  · exact Object.own_erase _ _

theorem other {o : Object} {k q : Key} {v dummy : V} (diff : q ≠ k) :
    (Gone o k v dummy).own q = o.own q := by
  rw [Gone,Object.own_erase_other _ diff,Object.own_put_other _ diff,Object.own_put_other _ diff]

theorem twice {k q : Text} {o : Object} {v dummy w next : V} {h : Classes.Store} {i : ObjectId}
    (node : h.node i = some o) (own : o.own (.string k) = some (.fresh v))
    (second : o.own (.string q) = some (.fresh w))
    (diff : Key.string q ≠ .string k)
    (ok : ProbeOK v dummy) (again : ProbeOK w next) :
    ∃ t, Tested i h [(k,v),(q,w)] t := by
  have first : (trip h i o (.string k) v dummy true).node i = some (Gone o (.string k) v dummy) :=
    Heap.node_setNode (Heap.node_setNode (Heap.node_setNode node _) _) _
  obtain ⟨t,tail,_⟩ := single first ((other diff).trans second) again
  exact ⟨t,.step ok.1 ok.2 (fun call => trip_probe call node own dummy) tail⟩

theorem sentinel (i : ObjectId) : ProbeOK (.object i) DataProbe.trial :=
  ⟨rfl,fun e => nomatch e⟩

end JsProof.Test262.IntlProbeRecord
