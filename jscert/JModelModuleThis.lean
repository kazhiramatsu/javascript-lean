import JModelModuleGoalRead
import JModelModuleThisRequest
import FlowModuleImportJobs

/-!
A fulfilled Script promise alone is insufficient. The awaiting function
must read both expected namespace exports and return a successful notice.
The forwarded reaction is checked even in the assertion-failure control.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ThisFile
open Test262 Test262.DynamicThis
open DynamicArgument (Namespace)
open ModuleImportComposition (Reported forwarded_iff)
open Flow (System Runs)
open Flow.Linear (machine)

variable {W Q R : Type} {sys : System W Q R} {s : W}
  {strict passed : Bool} {caller dep : Modules.File} {files : List Modules.File}
  {p : DynamicThis.Program} {m : Namespace} {r : Reply} {fn : String}

def Notification (passed : Bool) (r : Reply) :=
  Reported .resume passed true r.out ∧
    r.notices = notification r.out.notice ∧ r.script = .promise 4

theorem notified_iff (fn : String) : Notification passed r ↔ drive fn passed = some r := by
  have enqueue : Reported .resume passed true r.out ↔
      ModuleImportSpace.settled (.awaiting fn) passed = some r.out :=
    forwarded_iff (f := .awaiting fn)
  rw [Notification,enqueue,drive]
  constructor
  · rintro ⟨settled,notices,script⟩
    rw [settled,Option.bind_eq_bind,Option.bind_some,← notices,← script]
    rfl
  · intro h
    obtain ⟨out,ran,h⟩ := Objects.Assign.bind_some_iff.mp h
    cases h
    exact ⟨ran,rfl,rfl⟩

theorem failed_notice (fn : String) :
    ∃ r, Notification false r ∧ r.notices = [[.testError 0]] ∧
      r.out.state.lookup 4 = some (.settled ModuleDynamic.returned) ∧
      r.out.state.unhandled = [] := by
  obtain ⟨r,done,h⟩ := lifecycle fn false
  exact ⟨r,(notified_iff fn).mpr done,h.notices,h.certificate.finalValue,h.certificate.quiet⟩

theorem load_iff :
    Runs machine (DynamicArgumentComposition.dependency caller.name dep) s m s ↔
      DynamicArgument.load caller.name dep = some m := by
  rw [Flow.Linear.runs_iff,DynamicArgumentComposition.dependency_eq]
  cases DynamicArgument.load caller.name dep with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
  | some n =>
    exact ⟨fun h => congrArg (fun p => some p.1) (Option.some.inj h),fun h => by cases h; rfl⟩

def Client (sys : System W Q R) (s : W) (strict : Bool) (caller dep : Modules.File)
    (p : DynamicThis.Program) (m : Namespace) (r : Reply) :=
  Runs sys (GoalRead.readAs (Runtime.tokenize strict) parse caller.source) s p s ∧
  Runs machine (ThisRequest.request strict p.path) realm (sent strict p.path)
    (DynamicThis.enter strict realm p.path).2 ∧
  Modules.Parse.ascii (sent strict p.path).path = some dep.name ∧
  Runs machine (DynamicArgumentComposition.dependency caller.name dep) s m s ∧
  Runs machine (DynamicArgumentComposition.read m p.first) m.slots () m.slots ∧
  Runs machine (DynamicArgumentComposition.read m p.second) m.slots () m.slots ∧
  Notification true r

theorem client_iff : Client sys s strict caller dep p m r ↔ Ready strict caller dep p m r := by
  rw [Client,GoalRead.read_iff,and_iff_left rfl,ThisRequest.issued_iff,and_iff_left rfl,
    load_iff,ThisRequest.read_iff,ThisRequest.read_iff,notified_iff p.fn]
  constructor
  · rintro ⟨read,ask,resolution,graph,first,second,done⟩
    have original : DynamicThis.script false caller.source = some p := by
      cases strict
      · exact read
      · rw [Runtime.tokenize_strict] at read; exact read
    have yes : inspect p m = true := Bool.and_eq_true_iff.mpr ⟨first,second⟩
    obtain ⟨reply,ran,proof⟩ := lifecycle p.fn true
    cases Option.some.inj (ran.symm.trans done)
    refine ⟨parsed original strict,converted _ _,ask,resolution,DynamicArgument.loaded graph,
      ThisRequest.agrees_iff.mp first,ThisRequest.agrees_iff.mp second,proof,?_⟩
    rw [execute]
    rw [← yes] at ran
    refine Objects.Assign.bind_some_iff.mpr ⟨p,read,Objects.Assign.bind_some_iff.mpr ⟨_,ask,
      Objects.Assign.bind_some_iff.mpr ⟨(),?_,Objects.Assign.bind_some_iff.mpr ⟨_,graph,
        Objects.Assign.bind_some_iff.mpr ⟨_,ran,rfl⟩⟩⟩⟩⟩
    rw [guard,ite_eq_left (decide_eq_true resolution)]
    rfl
  · intro h
    have first := ThisRequest.agrees_iff.mpr h.first
    have second := ThisRequest.agrees_iff.mpr h.second
    have yes : inspect p m = true := Bool.and_eq_true_iff.mpr ⟨first,second⟩
    have e := h.execution
    unfold execute at e
    obtain ⟨_,_,e⟩ := Objects.Assign.bind_some_iff.mp e
    obtain ⟨_,_,e⟩ := Objects.Assign.bind_some_iff.mp e
    obtain ⟨_,_,e⟩ := Objects.Assign.bind_some_iff.mp e
    obtain ⟨_,loaded,e⟩ := Objects.Assign.bind_some_iff.mp e
    obtain ⟨_,done,e⟩ := Objects.Assign.bind_some_iff.mp e
    cases e
    rw [yes] at done
    exact ⟨h.source.read,h.request,h.resolved,loaded,first,second,done⟩

def GraphObservation (sys : System W Q R) (s : W) (strict : Bool) (files : List Modules.File) : Prop :=
  ∃ caller dep p m r, files = [caller,dep] ∧ Client sys s strict caller dep p m r

theorem file (sys : System W Q R) (s : W) : DynamicThis.Pass strict files ↔ GraphObservation sys s strict files := by
  unfold GraphObservation
  constructor
  · rintro ⟨caller,dep,p,m,r,rfl,h⟩
    exact ⟨caller,dep,p,m,r,rfl,client_iff.mpr h⟩
  · rintro ⟨caller,dep,p,m,r,rfl,h⟩
    exact ⟨caller,dep,p,m,r,rfl,client_iff.mp h⟩

end JsProof.JSCert.Registered.ThisFile
