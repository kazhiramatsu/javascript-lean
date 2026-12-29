import ObjectStringCallbackPush
import ObjectForInWalk

/-! The for-in body filters names through HasOwnProperty and appends
them to a separate array via the single-item Array.prototype.push rule.
The source and every other node remain unchanged throughout. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Enumerate
open Values
open Strings.CallbackLog (push pushed Pushed)
variable {S : Type}

def appendOwn (src dest : ObjectId) : ForIn.Body S := fun name h => do
  let source ← h.node src
  if (source.own (.string name)).isSome then
    let old ← h.node dest
    let (n,true) ← Arrays.lengthOf old | none
    let fresh ← push old n (.primitive (.text name))
    return h.setNode dest fresh
  else return h

inductive Appended (src dest : ObjectId) (name : Text) (h : Heap S) : Heap S → Prop where
  | skip : h.node src = some source → source.own (.string name) = none →
      Appended src dest name h h
  | push : h.node src = some source → source.own (.string name) = some d →
      h.node dest = some old → Pushed old n (.primitive (.text name)) fresh →
      Appended src dest name h (h.setNode dest fresh)

variable {h t : Heap S} {src dest i : ObjectId} {k : Text}

theorem appended (ok : appendOwn src dest k h = some t) : Appended src dest k h t := by
  unfold appendOwn at ok
  obtain ⟨source,node,ok⟩ := Assign.bind_some_iff.mp ok
  cases seen : source.own (.string k) with
  | none =>
    rw [seen] at ok
    cases ok
    exact .skip node seen
  | some d =>
    rw [seen] at ok
    obtain ⟨old,get,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨n,write⟩,_,pushOk⟩ := Assign.bind_some_iff.mp more
    cases write
    · cases pushOk
    obtain ⟨fresh,done,eq⟩ := Assign.bind_some_iff.mp pushOk
    cases eq
    exact .push node seen get (pushed done)

theorem append_keeps {c : ForIn.Cursor} {names : List Text}
    (walk : ForIn.Walk (appendOwn src dest) h c names t) (ne : i ≠ dest) :
    t.node i = h.node i := by
  induction walk with
  | done => rfl
  | skip _ _ ih => exact ih
  | emit _ ok _ ih =>
    rw [ih]
    cases appended ok with
    | skip => rfl
    | push => exact Heap.node_setNode_other _ ne _

end JsProof.Objects.Enumerate
