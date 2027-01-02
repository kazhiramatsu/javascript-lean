import JModelArrayProbeFile

/-! The additional sufficient certificate gives stronger facts about
the exception site than merely observing a caught TypeError. The
certificate is a proof premise, not an extra early length read in the
runtime trace of concat. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayProbeVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence require require_iff)
open Test262.SpeciesProbes (Realm V Action Native Reference initial Invalid)
open Test262.SpeciesScripts.SpeciesFlow (Code ResultCode)
variable {p : SpeciesProbes.Program} {h t u : Realm}

open Test262.SpeciesProbes (Counter)
open Test262.SpeciesScripts.SpeciesFlow (called loop loop_trace allocate allocation)
variable {source candidate : ObjectId} {x : Values.Number}

def Skipped (h : Realm) (source : ObjectId) (c : Counter) (m : ArrayCallback.Method) :=
  ∃ cb, SpeciesScripts.lookup h c.callback = some cb ∧ SpeciesScripts.callable h cb = true ∧
    Runs machine (loop source m cb) h .typeError h ∧
    ArrayCallback.Executes SpeciesScripts.ops h ⟨m,.object source,cb,none⟩ ⟨.typeError,h,[]⟩

def Unvisited (h : Realm) (source : ObjectId) : Action → Prop
  | .map c _ => Skipped h source c .map
  | .filter c _ => Skipped h source c .filter
  | .edit m => SpeciesEdits.Executes SpeciesScripts.species h source [] m (.typeError,h)

theorem rejects {name : String} {a : Action}
    (invalid : Invalid h source candidate x)
    (found : SpeciesScripts.objectNamed h name = some source)
    (ready : a.ready h = true) :
    Runs machine (invoke name a) h .typeError h ∧ Unvisited h source a := by
  cases a with
  | map c n =>
    obtain ⟨cb,seen,valid⟩ := SpeciesProbes.callback_value (c:=c) ready
    have stop := invalid.map valid
    exact ⟨Flow.VM.execution_iff.mp (called.mpr ⟨SpeciesScripts.installed .map,_,_,_,
      invalid.input found seen .map,_,stop,Nat.zero_le _,rfl⟩),
      cb,seen,valid,loop_trace.mpr ⟨_,stop,Nat.zero_le _,rfl⟩,stop⟩
  | filter c n =>
    obtain ⟨cb,seen,valid⟩ := SpeciesProbes.callback_value (c:=c) ready
    have stop := invalid.filter valid
    exact ⟨Flow.VM.execution_iff.mp (called.mpr ⟨SpeciesScripts.installed .filter,_,_,_,
      invalid.input found seen .filter,_,stop,Nat.zero_le _,rfl⟩),
      cb,seen,valid,loop_trace.mpr ⟨_,stop,Nat.zero_le _,rfl⟩,stop⟩
  | edit m =>
    exact ⟨Flow.VM.execution_iff.mp (SpeciesEdits.EditFlow.invoked.mpr
      ⟨SpeciesEdits.installed m,source,[],h,found,invalid.available,.empty,invalid.edit m⟩),
      invalid.edit m⟩

theorem certified (ok : SpeciesProbes.check p = true) :
    SpeciesProbes.valid p = true ∧ p.answer = false ∧ p.fault = .typeError ∧
    ∃ h source x, Execution p h h ∧
      SpeciesScripts.objectNamed h p.source = some source ∧
      Invalid h source p.queried.native.id x ∧
      (∀ n, Runs machine (allocate source n) h .typeError h) ∧
      Runs machine (invoke p.source p.action) h .typeError h ∧
      Unvisited h source p.action ∧ Runs machine (series (later p.action)) h () h := by
  obtain ⟨ok,h,run⟩ := SpeciesProbes.check_iff.mp ok
  obtain ⟨source,x,found,cert⟩ := run.input
  have bad := SpeciesProbes.invalid cert
  obtain ⟨abort,miss⟩ := rejects bad found run.ready
  have trace : Execution p h h := execution_iff.mpr
    ⟨⟨(SpeciesProbes.standard _).2,run.shared.1,run.assertion⟩,run.assignment,run.shared.2.1,
      run.shared.2.2.1,run.trace⟩
  refine ⟨ok,run.expected.1,run.expected.2,h,source,x,trace,found,bad,
    fun n => Flow.VM.execution_iff.mp (allocation.mpr (bad.reject n)),abort,miss,?_⟩
  obtain ⟨out,u,ran,_,rest⟩ := incident trace
  have eq := Option.some.inj ((Flow.Linear.runs_iff.mp abort).symm.trans (Flow.Linear.runs_iff.mp ran))
  cases eq
  exact rest

end JsProof.JSCert.Registered.ArrayProbeVM
