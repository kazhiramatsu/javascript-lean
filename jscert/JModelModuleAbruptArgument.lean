import JModelModuleAbruptCatch
import JModelModuleGoalRead

/-!
Let the source supply the two identifiers. A successful environment
setup and a distinct, available missing identifier suffice to derive
every execution. Both thrown objects are consumed synchronously by
their corresponding assertion. No promise or host request is created.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AbruptFile
open Test262 Test262.DynamicArgumentAbrupt
open DynamicOption.Interrupt (Store)
open Flow (Runs System)
open Flow.Linear (machine)
variable {W Q R : Type} {sys : System W Q R} {s : W}
variable {p : Subject} {strict : Bool} {src : String}

def Evidence (sys : System W Q R) (s : W) (strict : Bool) (src : String) (p : Subject) :=
  Runs sys (GoalRead.readAs (Runtime.tokenize strict) DynamicArgumentAbrupt.parse src) s p s ∧
  Realm.available p.missing = true ∧
  Runs machine (AbruptCatch.setup p) ({},realm p) (initialized p) ({},realm p) ∧
  p.missing ≠ p.binding

theorem setup_iff : Runs machine (AbruptCatch.setup p) ({},realm p) (initialized p) ({},realm p) ↔
    prepare p = some (initialized p) := by
  rw [Flow.Linear.runs_iff,AbruptCatch.setup_eq]
  cases prepare p with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
  | some env => exact ⟨fun eq => by cases eq; rfl,fun eq => by cases eq; rfl⟩

theorem distinct (h : Completed strict src p) : p.missing ≠ p.binding := by
  intro same
  have bad := h.unbound
  rw [same] at bad
  have lookup : Runtime.get (initialized p) p.binding = .error .reference := by
    rw [Runtime.get,bad]
    rfl
  have ran := h.getter
  rw [first,lookup] at ran
  cases ran

theorem stages (h : Evidence sys s strict src p) (store : Store) :
    Runs machine (AbruptBoundary.toGetter p (initialized p)) (store,realm p)
      (.abrupt (.error (.object 6))) (store,afterGetter p) ∧
    Runs machine (AbruptBoundary.toReference p (initialized p)) (store,afterGetter p)
      (.abrupt (.error (.object 7))) (store,afterBoth p) := by
  rw [Flow.Linear.runs_iff,AbruptBoundary.getter_eq,
    Flow.Linear.runs_iff,AbruptBoundary.reference_eq]
  exact evaluated store h.2.2.2

theorem synchronous (h : Evidence sys s strict src p) (store : Store) :
    Runs machine (AbruptCatch.execute p) (store,realm p) .undef (store,afterBoth p) := by
  obtain ⟨get,ref⟩ := stages h store
  refine Runs.bind_iff.mpr ⟨initialized p,(store,realm p),?_,?_⟩
  · rw [Flow.Linear.runs_iff,AbruptCatch.setup_eq,setup_iff.mp h.2.2.1]; rfl
  refine Runs.bind_iff.mpr ⟨_,_,get,Runs.bind_iff.mpr ⟨(),(store,afterGetter p),?_,?_⟩⟩
  · rw [Flow.Linear.runs_iff,AbruptCatch.accept_eq,catches_first]; rfl
  refine Runs.bind_iff.mpr ⟨_,_,ref,Runs.bind_iff.mpr ⟨(),(store,afterBoth p),?_,?_⟩⟩
  · rw [Flow.Linear.runs_iff,AbruptCatch.accept_eq,catches_second]; rfl
  · exact Flow.Linear.runs_iff.mpr rfl

theorem evidence_iff : Evidence sys s strict src p ↔ Completed strict src p := by
  constructor
  · intro h
    obtain ⟨get,ref⟩ := stages h {}
    rw [Flow.Linear.runs_iff,AbruptBoundary.getter_eq] at get
    rw [Flow.Linear.runs_iff,AbruptBoundary.reference_eq] at ref
    exact ⟨(GoalRead.read_iff.mp h.1).1,h.2.1,setup_iff.mp h.2.2.1,
      (references h.2.2.2).2.1,get,ref,fun b => AbruptCatch.execute_iff.mp (synchronous h b)⟩
  · intro h
    exact ⟨GoalRead.read_iff.mpr ⟨h.parsed,rfl⟩,h.absent,setup_iff.mpr h.ready,distinct h⟩

def Observation (sys : System W Q R) (s : W) (strict : Bool) (src : String) : Prop :=
  ∃ p, Evidence sys s strict src p ∧
    ∀ store, Runs machine (AbruptCatch.execute p) (store,realm p) .undef (store,afterBoth p)

theorem file (sys : System W Q R) (s : W) (strict : Bool) (src : String) :
    DynamicArgumentAbrupt.Pass strict src ↔
    Observation sys s strict src := by
  unfold Observation
  constructor
  · rintro ⟨p,h⟩
    have shape : Evidence sys s strict src p := evidence_iff.mpr h
    exact ⟨p,shape,synchronous shape⟩
  · rintro ⟨p,h,runs⟩
    exact ⟨p,{evidence_iff.mp h with completed := fun b => AbruptCatch.execute_iff.mp (runs b)}⟩

end JsProof.JSCert.Registered.AbruptFile
