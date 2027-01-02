import FlowArrayFromBuildRead
import FlowClassCopyVerify

/-! Lift verifyProperty to the constructor's heap. Both the ordinary copy
helper and the array constructor use the same trial, restoration and
deletion. The lifted plan preserves the profile-specific extra state. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBuildComposition
open Flow.Linear (Code effect machine fetch insist require sequence)
open Flow (Runs)
open Objects (ObjectId Key)
open Objects.Iteration
open Objects.Assign (indexKey lengthKey)
open IteratorBuild
open GeneratorMeta (V key)
variable {p : IteratorBuild.Program} {h t : Memory} {i : ObjectId} {v : V}

open Objects (Heap)
open Flow.Linear (store)

def probe {S : Type} (i : ObjectId) (name : List Nat) (old sample : V) : Code (Heap S) Unit :=
  .read fun h => fetch (h.node i) fun obj =>
    let k := Key.string name
    require (obj.own k = some (.fresh old)) <|
      let changed := obj.put k (.fresh sample)
      .write (h.setNode i changed) <| .read fun t =>
        let restored := changed.put k (.fresh old)
        .write (t.setNode i restored) <| .read fun u =>
          .write (u.setNode i (restored.erase k)) (.done ())

theorem probe_store {S : Type} (h : Heap S) (i : ObjectId) (name : List Nat) (old sample : V) :
    store (probe i name old sample) h = CopyScripts.verify h i name old sample := by
  rw [probe,Flow.Linear.store_read,CopyScripts.verify]
  apply Flow.Linear.store_lookup
  intro obj
  dsimp only [require]
  by_cases ok : obj.own (.string name) = some (.fresh old)
  · rw [ite_eq_left ok,ite_eq_left ok]; rfl
  · rw [ite_eq_right ok,ite_eq_right ok]; rfl

theorem ordinary {i name old sample} {h t : CopyScripts.Realm} :
    Runs machine (probe i name old sample) h () t ↔
      Runs machine (CopyScripts.CopyFlow.verify i name old sample) h () t := by
  rw [Flow.Linear.store_iff,probe_store,Flow.Linear.runs_iff,
    CopyScripts.CopyFlow.verify_effect]
  cases CopyScripts.verify h i name old sample with
  | none => exact ⟨fun x => (nomatch x),fun x => (nomatch x)⟩
  | some final =>
    rw [Option.map_some,Option.some.injEq,Option.some.injEq]
    exact ⟨fun x => by cases x; rfl,fun x => congrArg Prod.snd x⟩

theorem destructive {n : Nat}
    (ran : Runs machine (probe i [48] (ArrayFrom.index n) (trial n)) h () t)
    (call : Objects.Calls State) :
    CopyScripts.Probed call h i (indexKey 0) (ArrayFrom.index n) (trial n) t ∧
    ∃ obj, t.node i = some obj ∧ obj.own (indexKey 0) = none := by
  rw [Flow.Linear.store_iff,probe_store] at ran
  exact checked_index (gen:=false) (seed:=0) (x:=0) ran call

end JsProof.Test262.IteratorBuildComposition
