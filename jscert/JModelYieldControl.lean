import JModelGeneratorNext

/-!
A client looks up next before every call. A successful call commits the precise generator continuation and heap before a client inspects its result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.YieldControl
open Test262 Objects
open GeneratorControl (V Host)
open GeneratorPause (State)
open GeneratorNext (PlanFor memory)
open Flow (Runs)
open Flow.Linear (Code)
open GeneratorControlComposition (Fits engine)

structure Protocol (χ S : Type) where
  host : Host χ S
  make : GeneratorPause.Make S
  iterator : S → ObjectId
  read : S → Option V
  nextFn : S → ObjectId

variable {χ S A : Type} {m : Protocol χ S} {s t : State χ S} {input : V} {id : ObjectId}
  {actions : χ → Code S V}

def Protocol.methods (m : Protocol χ S) (op : χ) : Code S V :=
  .action (fun h => m.host h op) "host operation"

theorem Protocol.fits (m : Protocol χ S) : Fits m.host m.methods :=
  fun _ _ => Flow.Linear.action _ _ _

abbrev system (actions : χ → Code S V) := engine (memory (χ := χ)) actions

def Trace (actions : χ → Code S V) (plan : PlanFor χ S A) (s : State χ S) (v : A) (t : State χ S) :=
  Flow.VM.Trace (Flow.Linear.Port.expand memory actions)
    (Flow.VM.start plan s) (Flow.VM.start (.done v) t)

theorem execution {plan : PlanFor χ S A} {v : A} :
    Trace actions plan s v t ↔ Runs (system actions) plan s v t :=
  Flow.VM.execution_iff

def result : Objects.Completion ObjectId → PlanFor χ S ObjectId
  | .normal i => .done i
  | _ => .blocked "abrupt generator completion"

theorem result_iff {r : Objects.Completion ObjectId} :
    Runs (system actions) (result r) s id t ↔ r = .normal id ∧ s = t := by
  cases r with
  | normal i =>
    constructor
    · intro h; cases h; exact ⟨rfl,rfl⟩
    · rintro ⟨h,rfl⟩; cases h; exact .done
  | typeError | throwValue =>
    exact ⟨fun h => (by cases h),fun h => (by cases h.1)⟩

def call (m : Protocol χ S) (input : V) : PlanFor χ S ObjectId :=
  .read fun a =>
    if m.read a.store = some (.object (m.nextFn a.store)) then
      (GeneratorNext.resume m.make input).bind result
    else .blocked "next method"

def Called (m : Protocol χ S) (s : State χ S) (input : V) (id : ObjectId) (t : State χ S) :=
  m.read s.store = some (.object (m.nextFn s.store)) ∧
    Generator.Resumed (GeneratorPause.ops m.host m.make input (m.iterator s.store))
      s () (.object (m.iterator s.store)) (.normal id,t)

theorem call_iff (ok : Fits m.host actions) :
    Runs (system actions) (call m input) s id t ↔ Called m s input id t := by
  rw [call,Runs.read_iff,Called]
  by_cases h : m.read s.store = some (.object (m.nextFn s.store))
  · rw [ite_eq_left h,and_iff_right h,Runs.bind_iff]
    constructor
    · rintro ⟨c,u,run,yes⟩
      obtain ⟨rfl,rfl⟩ := result_iff.mp yes
      exact (GeneratorNext.resumed ok _).mp run
    · intro run
      exact ⟨_,_,(GeneratorNext.resumed ok _).mpr run,result_iff.mpr ⟨rfl,rfl⟩⟩
  · rw [ite_eq_right h]
    exact ⟨fun v => (by cases v),fun v => (h v.1).elim⟩

theorem invokes (ok : Fits m.host actions) :
    Trace actions (call m input) s id t ↔
      m.read s.store = some (.object (m.nextFn s.store)) ∧
      GeneratorPause.invoke m.host m.make s input = some (.normal id,t) := by
  rw [execution,call_iff ok,Called,GeneratorPause.resumed_iff,GeneratorPause.observed_iff]

theorem unique (ok : Fits m.host actions) {other : ObjectId} {u : State χ S}
    (x : Trace actions (call m input) s id t) (y : Trace actions (call m input) s other u) :
    id = other ∧ t = u := by
  have eq := (invokes ok |>.mp x).2.symm.trans (invokes ok |>.mp y).2
  cases eq
  exact ⟨rfl,rfl⟩

end JsProof.JSCert.Registered.YieldControl
