import FlowAsyncDelegateAdvance

/-! Start the requests from the selected origin. The synchronous check
    happens before the continuation can run. The receipt records the
    opening queue and both snapshots from the first request. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncDelegateComposition
open AsyncDelegate

variable {sys : System} {s t u : Machine} {h g : Store}
  {w : World} {x : Step} {xs ys : List Step} {j : Turn}

variable {p : AsyncDelegate.Program} {o : Origin} {proc : Process} {c : Client} {last : Machine}

structure Start where
  origin : Origin
  tasks : Machine
  result : Process

def first (p : AsyncDelegate.Program) : World := ⟨initial p.setup,empty,[]⟩

def synchronous (p : AsyncDelegate.Program) : Code Origin :=
  (invokeGenerator p).bind fun o =>
    if syncCheck p o then .done o else .blocked "failed synchronous check"

theorem sync_iff :
    Flow.Runs sys (synchronous p) (first p) o w ↔
      activate p = some o ∧ syncCheck p o = true ∧ w = ⟨o.sync,empty,[]⟩ := by
  rw [first,synchronous,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,called,checked⟩
    obtain ⟨run,rfl⟩ := invoke_iff.mp called
    split at checked
    next ok => cases checked; exact ⟨run,ok,rfl⟩
    next => cases checked
  · rintro ⟨ran,ok,rfl⟩
    exact ⟨_,_,invoke_iff.mpr ⟨ran,rfl⟩,by rw [ite_eq_left ok]; exact .done⟩

def initialRequest (p : AsyncDelegate.Program) : Code Start :=
  (synchronous p).bind fun o =>
    (opening o.mode p.observer.tail).bind fun s =>
      (process p.setup o.mode).bind fun proc => .done ⟨o,s,proc⟩

theorem first_iff :
    Flow.Runs sys (initialRequest p) (first p) ⟨o,s,proc⟩ w ↔
      activate p = some o ∧ syncCheck p o = true ∧ proc.opening p = some s ∧
      Advanced p.setup o proc ∧
      w = ⟨proc.final,readyClient proc.delay proc.answer p.observer.tail,[]⟩ := by
  rw [initialRequest,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,sync,rest⟩
    obtain ⟨start,check,rfl⟩ := sync_iff.mp sync
    obtain ⟨_,_,init,tail⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨launch,rfl⟩ := opening_iff.mp init
    obtain ⟨_,_,step,last⟩ := Flow.Runs.bind_iff.mp tail
    cases last
    obtain ⟨advanced,_,steps,eq⟩ := process_iff.mp step
    rw [opening_agrees advanced] at launch
    rw [arrival_unique launch steps] at eq
    exact ⟨start,check,launch,advanced,eq⟩
  · rintro ⟨start,check,launch,advanced,rfl⟩
    obtain ⟨_,launched,steps⟩ := arrival proc.delay proc.answer p.observer.tail
    cases Option.some.inj (launch.symm.trans launched)
    rw [← opening_agrees advanced] at launch
    exact ⟨o,_,sync_iff.mpr ⟨start,check,rfl⟩,
      Flow.Runs.bind_iff.mpr ⟨s,_,opening_iff.mpr ⟨launch,rfl⟩,
        Flow.Runs.bind_iff.mpr ⟨proc,_,process_iff.mpr ⟨advanced,_,steps,rfl⟩,.done⟩⟩⟩

end JsProof.Test262.AsyncDelegateComposition

#print axioms JsProof.Test262.AsyncDelegateComposition.sync_iff
#print axioms JsProof.Test262.AsyncDelegateComposition.first_iff
