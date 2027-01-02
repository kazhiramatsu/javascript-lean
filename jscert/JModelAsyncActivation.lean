import JModelAsyncArgumentWrites

/-!
The synchronous prefix selects the actual promise client. Direct and
explicit calls resolve different receivers. A failing initializer
records rejection before body entry. Argument writes use the live map.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Activation
open Test262 Flow.Linear AsyncMachine
open AsyncActivation (Client Profile Snapshot bindThis driver Complete normal typeError)

def Memory : AsyncActivation.Program → Type
  | .arguments _ => AsyncActivation.Frame
  | .expectRejection => Snapshot
  | .fresh _ => Objects.Heap Unit
  | .receives | .direct => Unit

def seed (strict : Bool) : (p : AsyncActivation.Program) → Memory p
  | .arguments a => initial a strict
  | .expectRejection => ⟨.undef,[],normal⟩
  | .fresh _ => AsyncActivation.realm
  | .receives | .direct => ()

def failure : Code Snapshot Client :=
  .read fun old =>
  .write {old with log:=old.log ++ [.capability,.initialize]} <|
  .read fun init =>
    let v := AsyncActivation.operand .null
    fetch (AsyncActivation.failCall init (.invoke v) v) fun failed =>
    .write failed (.done (.rejection failed.result.isRejection))

def enter (strict : Bool) : (p : AsyncActivation.Program) → Code (Memory p) Client
  | .arguments a =>
    (writes a).bind fun r => .done (.arguments r.first r.second)
  | .expectRejection => failure
  | .fresh _ =>
    .read fun h =>
    fetch (h.node 2) fun obj =>
      .done (.instanceCheck (decide (Objects.Prototypes.walk h 1 obj.prototype 1 = some true)))
  | .receives =>
    .done (.forwarded (decide (bindThis 3 strict (.explicit 4) = .object 4)))
  | .direct =>
    .done (.helper (decide (bindThis 3 strict .absent = .object 3)))

theorem entry (p : AsyncActivation.Program) (strict : Bool) :
    ∃ t, effect (enter strict p) (seed strict p) = some (p.client strict,t) := by
  cases p with
  | arguments w =>
    change ∃ t, effect ((writes w).bind _) (initial w strict) = _
    rw [sequence,update]
    exact ⟨_,rfl⟩
  | _ => exact ⟨_,rfl⟩

theorem preBody (old : AsyncActivation.V) :
    Ends failure ⟨old,[],normal⟩ (.rejection true)
      ⟨old,[.capability,.initialize,.invoke (.primitive .null),.reject typeError],.rejected typeError⟩ :=
  trace_iff.mpr rfl

variable {W : Type} {w : W} {p : AsyncActivation.Program} {strict : Bool} {c : Client}

def Prefix (w : W) (strict : Bool) (p : AsyncActivation.Program) (c : Client) :=
  ∃ t, Ends (Cell.right.embed (enter strict p)) (w,seed strict p) c (w,t)

theorem prefix_iff : Prefix w strict p c ↔ p.client strict = c := by
  obtain ⟨_,run⟩ := entry p strict
  constructor
  · rintro ⟨_,first⟩
    exact (unique (trace_iff.mpr run) (preserved.mp first).2).1
  · rintro rfl
    exact ⟨_,preserved.mpr ⟨rfl,trace_iff.mpr run⟩⟩

theorem outcome {s t js} (run : AsyncDriver.Path w (driver c) s js t) :
    Complete c s t ∧ js = c.jobs ∧ t.data = c.goal ∧ t.tasks.unhandled = [] := by
  obtain ⟨first,last,all⟩ := AsyncActivation.complete c
  have ok := AsyncDriver.path_iff.mp run
  have start := Option.some.inj (ok.start.symm.trans all.launch)
  subst first
  obtain ⟨order,rfl⟩ := ok.steps.deterministic all.jobs
  exact ⟨all,order,of_decide_eq_true ok.accepted.1,ok.accepted.2⟩

theorem unhandled (w : W) :
    ¬ AsyncDriver.Executes w (driver AsyncActivation.orphan) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,blocked⟩ := AsyncActivation.observed_but_unhandled
  exact fun h => blocked (AsyncDriver.executes_iff.mp h)

end JsProof.JSCert.Registered.Activation
