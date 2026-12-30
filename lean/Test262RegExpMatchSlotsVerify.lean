import Test262RegExpMatchSlotsWrite

/-! Relate the flag assertion, trial writes, restoration and deletion
to the very array cell supplied by the regular expression evaluation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpMatchSlots
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpResultProbe (Flags verify VerifiedAt verified_at)

def probe (h : World) (i : ObjectId) (k : Text) (f : Flags) : Option World := do
  let o ← h.node i
  let (n,_) ← Arrays.lengthOf o
  let j ← (Key.string k).arrayIndex
  guard (decide (j < n))
  verify h i k f

def Probed (h : World) (i : ObjectId) (k : Text) (f : Flags) (t : World) :=
  VerifiedAt h i k f t ∧
  ∃ o n w j old v, h.node i = some o ∧ Arrays.lengthOf o = some (n,w) ∧
    (Key.string k).arrayIndex = some j ∧ j < n ∧ o.own (.string k) = some (.fresh old) ∧
    RegExpResultProbe.trial old = some v ∧ Cycle o n w (.string k) old v ∧
    t = CopyScripts.probe h i o (.string k) old v

theorem probed (ok : probe h i k f = some t) : Probed h i k f t := by
  obtain ⟨o,node,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨n,w⟩,size,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨j,index,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨_,valid,verified⟩ := Assign.bind_some_iff.mp more
  have small : j < n := of_decide_eq_true (GeneratorMeta.guarded valid)
  refine ⟨verified_at verified,?_⟩
  obtain ⟨_,_,more⟩ := Assign.bind_some_iff.mp verified
  obtain ⟨d,_,more⟩ := Assign.bind_some_iff.mp more
  cases d with
  | accessor => cases more
  | data old _ _ _ =>
    obtain ⟨_,_,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨v,trial,done⟩ := Assign.bind_some_iff.mp more
    obtain ⟨a,hit,own,result⟩ := CopyScripts.verified_iff.mp done
    rw [node] at hit
    cases hit
    exact ⟨o,n,w,j,old,v,node,size,index,small,own,trial,cycle_length size index small own v,result⟩


end JsProof.Test262.RegExpMatchSlots
