import JModelAsyncWaitFields

/-!
The boundary loop first fills all twenty cells. Two distinct
ToIndex evaluations then select the byte positions of store and
waitAsync. Each operation uses its own validated result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitIndex
open Test262 Test262.AsyncAtomicBoundary
open AtomicViews (Generator Instruction)
open Objects.DataViews (Bytes)
open AsyncWaitInput (fetch_iff)
open AsyncWaitEnroll (step_iff)
open Flow.Linear (Code machine fetch effect)
variable {big little : Bool} {g : Generator} {h k : Bytes} {op : AtomicAccess.Op}
  {n : Values.Number} {build : Nat → Instruction}

def indexed (big little : Bool) (g : Generator) (op : AtomicAccess.Op)
    (build : Nat → Instruction) : Code Bytes Unit :=
  fetch g.raw fun raw =>
    let validate := AtomicGate.check op ⟨some (physical big),true⟩ (AtomicViews.indexOf raw)
    fetch (effect validate ()) fun
      | (.ok atIndex,_) => AsyncWaitBytes.access (element big) little (build atIndex.index)
      | _ => .blocked "invalid boundary index"

theorem indexed_iff (raw : g.raw = some n) (loc : reaches big n g.index op) :
    Flow.Runs machine (indexed big little g op build) h () k ↔
      AtomicViews.Accessed (element big) little h (build g.index) k := by
  have checked := Flow.Linear.runs_iff.mp (AsyncMachine.relation.mp (AtomicGate.check_iff.mpr loc))
  rw [indexed,raw]
  change Flow.Runs machine (fetch (effect _ ()) _) h () k ↔ _
  rw [checked]
  exact AsyncWaitBytes.access_iff

def cycle (big little : Bool) (g : Generator) : Code Bytes Unit :=
  let b := loop big
  (AsyncWaitBytes.execute (element big) little (AtomicViews.fill b.clear (List.range 20))).bind fun _ =>
    (indexed big little g .store (fun i => .shared i (.write true b.stored) .discard)).bind fun _ =>
      indexed big little g .waitAsync (fun i => .shared i b.op (.literal b.expected b.message))

theorem cycle_iff : Flow.Runs machine (cycle big little g) h () k ↔
    AtomicViews.History (element big) little h ((loop big).iteration g) k := by
  obtain ⟨_,raw,_,store,read⟩ := two_indices big g
  rw [cycle,step_iff,← AsyncWaitBytes.execute_iff,AsyncWaitBytes.execute,
    AtomicViews.Boundary.iteration,AsyncWaitBytes.execute,Flow.Series.append]
  apply exists_congr
  intro mid
  apply and_congr_right
  intro _
  rw [step_iff,Flow.Series.cons]
  apply exists_congr
  intro u
  rw [indexed_iff raw store,indexed_iff raw read,AsyncWaitBytes.access_iff,Flow.Series.cons]
  constructor
  · rintro ⟨one,two⟩
    exact ⟨one,k,AsyncWaitBytes.access_iff.mpr two,Flow.Series.empty.mpr rfl⟩
  · rintro ⟨one,v,two,last⟩
    cases Flow.Series.empty.mp last
    exact ⟨one,AsyncWaitBytes.access_iff.mp two⟩

end JsProof.JSCert.Registered.AsyncWaitIndex
