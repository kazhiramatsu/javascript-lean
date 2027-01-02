import JModelAsyncWaitIteration

/-!
Keep the two initial reads distinct, resume the worker for each
primitive answer and perform one final join after the loop. The
private byte history and the settled ledger must both coincide.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitProduce
open Test262 Test262.AsyncAtomicBoundary
open AtomicViews (Generator)
open Objects.DataViews (Bytes)
open AsyncAtomicAgent (Ledger)
open AsyncAtomicFast (newlyStarted)
open AsyncWaitFields (World ledger ledger_run byte_run)
open AsyncWaitIteration (resume answer collect)
open AsyncWaitEnroll (step_iff)
open Flow.Linear (Code machine)
open Values (Text)
variable {big little : Bool} {gs : List Generator} {h k : Bytes} {out : Ledger} {xs : List Text}

def run (big little : Bool) (gs : List Generator) : Code World (List Text) :=
  (AsyncWaitFields.bytes.lift id (AsyncWaitBytes.execute (element big) little (AsyncAtomicBoundary.start big))).bind fun _ =>
    (ledger.lift id (resume big 0 (.literal .zero) 0)).bind fun a =>
      (ledger.lift id (resume big 37 (.literal .zero) 0)).bind fun b =>
        (collect big little gs).bind fun data =>
          (ledger.lift id (SourceQueue.update fun l => l.settle 0 AsyncAtomicAgent.unit)).bind
            fun _ => .done (outputs a b data)

theorem projected (ok : Produced big little gs h xs k out) :
    Flow.Runs machine (run big little gs) (h,newlyStarted) xs (k,out) := by
  obtain ⟨mid,s,t,u,a,b,items,mem,_,first,readA,second,readB,rest,rfl,last⟩ := ok.steps
  rw [run,step_iff]
  refine ⟨_,byte_run (AsyncWaitBytes.execute_iff.mpr mem) _,?_⟩
  refine Flow.Runs.bind_iff.mpr ⟨_,_,ledger_run (answer first readA) _,?_⟩
  refine Flow.Runs.bind_iff.mpr ⟨_,_,ledger_run (answer second readB) _,?_⟩
  refine Flow.Runs.bind_iff.mpr ⟨_,_,AsyncWaitIteration.projected rest,?_⟩
  exact step_iff.mpr ⟨_,ledger_run (SourceQueue.update_iff.mpr last) _,.done⟩

theorem run_iff : Flow.Runs machine (run big little gs) (h,newlyStarted) xs (k,out) ↔
    Produced big little gs h xs k out := by
  constructor
  · intro ran
    obtain ⟨_,_,ok⟩ := produce big little gs h
    obtain ⟨rfl,same⟩ := (AsyncWaitData.unique (projected ok)).mp ran
    cases same
    exact ok
  · exact projected

theorem determined (ran : Flow.Runs machine (run big little gs) (h,newlyStarted) xs (k,out)) :
    xs = reports gs ∧ Flow.Runs machine (AsyncWaitBytes.execute (element big) little (code big gs))
      h () k ∧ AsyncAtomicFast.Left out (1 + (1 + (1 + gs.length))) := by
  obtain ⟨_,_,chosen⟩ := produce big little gs h
  have ok := run_iff.mp ran
  exact ⟨((AsyncWaitData.unique (projected chosen)).mp ran).1.symm,
    AsyncWaitBytes.execute_iff.mpr ok.bytes,ok.left⟩

end JsProof.JSCert.Registered.AsyncWaitProduce
