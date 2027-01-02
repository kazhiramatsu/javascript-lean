import JModelArrayLiteralExpression

/-! A prototype write must begin with an absent element and a usable
array length. Installation updates length and then fixes the data flags. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayLiteralVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence require require_iff)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Query (Reads)
open Objects.Arrays (Factory Contents Slots)
open Test262.LiteralScripts (Realm V Expression Base Statement factory)
open Test262.SearchScripts.SearchFlow (Code)
variable {h t : Realm} {i : ObjectId} {es : Contents} {ys : Slots}

open Flow.Linear (insist runs_iff)
open Flow.Linear.Gate (found)
open Flow.Linear.Commands (receipt)
open Test262.ArrayScripts (arrayProto)

def install (k : Key) (v : V) : Code Unit :=
  .read fun h =>
  fetch (h.node arrayProto) fun o =>
    insist (k.arrayIndex.isSome && (o.own k).isNone) <|
    fetch (Arrays.lengthOf o) fun state =>
      let change := Arrays.writeElement o state.1 state.2 k v
      insist change.1 <|
        .write (h.setNode arrayProto (change.2.put k (.data v false false true))) (.done ())

theorem install_effect (k v h) :
    effect (install k v) h = (LiteralScripts.prototype h k v).map receipt := by
  rw [install,effect,LiteralScripts.prototype]
  apply found
  intro o
  dsimp only [LiteralScripts.install]
  cases k.arrayIndex with
  | none => rfl
  | some idx =>
    cases o.own k with
    | some d => rfl
    | none =>
      cases Arrays.lengthOf o with
      | none => rfl
      | some pair =>
        obtain ⟨n,w⟩ := pair
        change effect (insist (Arrays.writeElement o n w k v).1
          (.write (h.setNode arrayProto ((Arrays.writeElement o n w k v).2.put k
            (.data v false false true))) (.done ()))) h =
          ((if (Arrays.writeElement o n w k v).1 then
            some ((Arrays.writeElement o n w k v).2.put k (.data v false false true))
           else none).bind fun next => some (h.setNode arrayProto next)).map receipt
        cases Arrays.writeElement o n w k v with
        | mk did next =>
          cases did <;> rfl

theorem installed {k : Key} {v : V} (run : Runs machine (install k v) h () t) :
    ∃ o next index n w, h.node arrayProto = some o ∧
      t = h.setNode arrayProto next ∧ t.node arrayProto = some next ∧
      k.arrayIndex = some index ∧ o.own k = none ∧ Arrays.lengthOf o = some (n,w) ∧
      Arrays.lengthOf next = some (if Arrays.eligible n k then k.arrayIndex.getD 0 + 1 else n,w) ∧
      next.own k = some (.data v false false true) ∧
      ∀ q, q ≠ k → q ≠ Assign.lengthKey → next.own q = o.own q := by
  rw [runs_iff,install_effect] at run
  obtain ⟨after,ok,post⟩ := Assign.map_some run
  cases post
  unfold LiteralScripts.prototype at ok
  obtain ⟨o,node,built⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨next,effect,eq⟩ := Assign.bind_some_iff.mp built
  cases eq
  obtain ⟨index,n,w,idx,empty,before,size,data,rest⟩ := LiteralScripts.install_effect effect
  exact ⟨_,_,_,_,_,node,rfl,Heap.node_setNode node _,idx,empty,before,size,data,rest⟩

end JsProof.JSCert.Registered.ArrayLiteralVM
