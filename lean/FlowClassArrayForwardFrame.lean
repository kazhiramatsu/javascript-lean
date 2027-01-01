import FlowClassSlotFile
import FlowClassLinearFallback
import FlowLinearIsolate
import Test262Forward

/-! Instantiate on the caller's existing node table. The parameter
    map then follows each statement of the ordinary arguments model. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ForwardScripts.ForwardFlow
open Objects
open ArgumentScripts (Frame)
open FrameScripts (Table Closure)
open Flow.Linear (effect fetch insist emit)
open Flow.Linear.Query (Reads)
open Flow (Runs)

open ArgumentScripts.MapFlow (launch Move make focus frame sequenceOf inputs)

abbrev Code := Flow.Linear.Code Realm

theorem entered {strict h p m} :
    Move (launch strict p) (environment h) m ↔ Started strict h p m := by
  rw [Move,launch,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨vs,store,read,more⟩
    obtain ⟨args,rfl⟩ :=
      (Flow.Linear.returning (ArgumentScripts.MapFlow.inputs_effect ..)).mp read
    obtain ⟨i,a,created,start⟩ := Flow.Runs.bind_iff.mp more
    exact ⟨vs,i,a,args,ArgumentScripts.MapFlow.made.mp created,
      (ArgumentScripts.MapFlow.unpack (ArgumentScripts.MapFlow.prepare_effect ..)).mp start⟩
  · rintro ⟨vs,i,a,args,created,start⟩
    refine ⟨vs,environment h,?_,Flow.Runs.bind_iff.mpr ⟨i,a,?_,?_⟩⟩
    · exact (Flow.Linear.returning (ArgumentScripts.MapFlow.inputs_effect ..)).mpr ⟨args,rfl⟩
    · exact ArgumentScripts.MapFlow.made.mpr created
    · exact (ArgumentScripts.MapFlow.unpack (ArgumentScripts.MapFlow.prepare_effect ..)).mpr start

theorem prepared {strict h p m} :
    Move (ArgumentScripts.MapFlow.compile strict false p) (environment h) m ↔
      Prepared strict h p m := by
  rw [ArgumentScripts.MapFlow.compile,ArgumentScripts.MapFlow.chain]
  constructor
  · rintro ⟨first,a,b⟩
    exact ⟨first,entered.mp a,ArgumentScripts.MapFlow.sequence_iff.mp b⟩
  · rintro ⟨first,a,b⟩
    exact ⟨first,entered.mpr a,ArgumentScripts.MapFlow.sequence_iff.mpr b⟩

def activate (strict : Bool) (p : ArgumentScripts.Program) : Code Frame :=
  .read fun h =>
    (Flow.Linear.isolate (environment h) (ArgumentScripts.MapFlow.compile strict false p)).bind
      fun pair => .done (frame pair.1 pair.2)

theorem activate_iff {strict h p m t} :
    Runs Flow.Linear.machine (activate strict p) h m t ↔ Prepared strict h p m ∧ t = h := by
  rw [activate,Runs.read_iff,Runs.bind_iff]
  constructor
  · rintro ⟨⟨r,u⟩,after,head,tail⟩
    obtain ⟨move,rfl⟩ := Flow.Linear.isolate_iff.mp head
    cases tail
    exact ⟨prepared.mp move,rfl⟩
  · rintro ⟨source,rfl⟩
    exact ⟨(focus m,m.heap),_,Flow.Linear.isolate_iff.mpr ⟨prepared.mpr source,rfl⟩,.done⟩

theorem activate_reads (strict p h) :
    Reads h (activate strict p) (prepare strict h p) := by
  apply Flow.Linear.effect_of_implements (f := fun s => (prepare strict s p).map fun x => (x,s))
  intro s m t
  rw [activate_iff,← prepare_iff]
  dsimp only
  cases prepare strict s p with
  | none => exact ⟨(fun ⟨eq,_⟩ => nomatch eq),fun eq => nomatch eq⟩
  | some x =>
    constructor
    · rintro ⟨eq,rfl⟩; cases eq; rfl
    · intro eq; cases eq; exact ⟨rfl,rfl⟩

end JsProof.Test262.ForwardScripts.ForwardFlow
