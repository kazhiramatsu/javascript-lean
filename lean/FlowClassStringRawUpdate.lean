import FlowClassStringRawFile
import FlowClassOrdinarySet
import Test262StringRawAssign

/-! A successful Set against a throwing setter dispatcher is necessarily a data write. On an array with length it therefore lifts to the full frame rule for every possible dispatcher. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringRawAssign.AssignFlow
open Objects
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State proto getter)
open StringScripts.StringFlow (Code V get get_effect)
open StringRaw.RawFlow (call call_iff create create_iff store store_iff resolve resolve_iff)
open Objects.StringRaw (rawKey)
open Values (Text Datum)

def reject : Calls State := fun _ _ _ h => (.typeError,h)

def fire : Flow.OrdinaryAccess.Dispatcher State Empty Empty :=
  fun _ _ _ => .done .typeError

theorem fires : Flow.OrdinaryAccess.Dispatches machine fire reject := by
  intro fn v args
  exact Flow.Effect.Implements.done _

theorem actual {h i v d t}
    (ok : Write reject h rawKey v (.object i) d (.normal true,t)) :
    allowed d = true ∧ WriteData h rawKey v (.object i) (.normal true,t) := by
  cases ok with
  | absent data | data data => exact ⟨rfl,data⟩

theorem write_iff {h : World} {i v t} : Written h i v t ↔
    (∃ o length, h.node i = some o ∧ Arrays.lengthOf o = some length) ∧
    Set reject h i rawKey v (.object i) h.nodes.length (.normal true,t) := by
  constructor
  · rintro ⟨all,_,_,n,w,node,_,length,_⟩
    exact ⟨⟨_,(n,w),node,length⟩,all reject⟩
  rintro ⟨⟨o,len,node,size⟩,hit,found,ok⟩
  obtain ⟨good,data⟩ := actual ok
  apply written
  have written := writeData_iff.mp data
  rw [writeData,node] at written
  dsimp only at written
  rw [write,found.run]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [ite_eq_left good,node]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [size]
  cases raw : o.replacement rawKey v with
  | none => rw [raw] at written; cases written
  | some d => rw [raw] at written; cases written; rfl

def changeRaw (i : ObjectId) (v : V) : Code Unit :=
  .read fun h => fetch (h.node i) fun o => fetch (Arrays.lengthOf o) fun _ =>
    (Flow.OrdinaryAccess.set fire i rawKey v (.object i) h.nodes.length).bind fun result =>
      expectTrue (decide (result = .normal true))

theorem change_iff {i v h t} : Flow.Runs machine (changeRaw i v) h () t ↔ Written h i v t := by
  rw [changeRaw,Flow.Runs.read_iff,write_iff]
  constructor
  · intro ran
    rw [Flow.Linear.runs_iff,Flow.Linear.lookup,Option.bind_eq_bind,Assign.bind_some_iff] at ran
    obtain ⟨o,node,tail⟩ := ran
    rw [Flow.Linear.lookup,Option.bind_eq_bind,Assign.bind_some_iff] at tail
    obtain ⟨len,size,wrote⟩ := tail
    obtain ⟨result,u,write,check⟩ := Flow.Runs.bind_iff.mp (Flow.Linear.runs_iff.mpr wrote)
    obtain ⟨eq,rfl⟩ := (Confirms.test ..).run.mp check
    cases of_decide_eq_true eq
    exact ⟨⟨o,len,node,size⟩,Objects.set_iff.mpr
      ((Flow.OrdinaryAccess.set_iff fires ..).mp write)⟩
  rintro ⟨⟨o,len,node,size⟩,wrote⟩
  rw [node,fetch,size,fetch]
  exact Flow.Runs.bind_iff.mpr ⟨_,_,(Flow.OrdinaryAccess.set_iff fires ..).mpr
    (Objects.set_iff.mp wrote),(Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

end JsProof.Test262.StringRawAssign.AssignFlow
