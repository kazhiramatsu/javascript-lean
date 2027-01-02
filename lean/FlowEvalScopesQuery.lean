import FlowEvalScopesFrame

/-!
Resolve the eval binding before the inner parse. The direct-call bit
comes from the reference form. An alias to the same evaluator still
starts from the outer records. The body plan can run with arbitrary
caller records and uses the shared PerformEval transfer rules.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalScopesComposition
open Flow.Linear
open Values (Text)
open GeneratorMeta (V key num str flag)
open Objects.Compound
open EvalScopes (State context evaluator)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store)
variable {s t u : State} {caller direct strict : Bool} {text : Text}
  {v : V} {name : String}
open EvalScopes (Query Route)
variable {kind : Route} {q : Query}


def query (strict : Bool) : Query → Code State V
  | .receiver => .read fun s => .done s.receiver
  | .identifier => load strict "x"
  | .compare left name => (load strict name).bind fun v =>
    .done (flag (GeneratorMeta.strict (.primitive (.text left)) v))

theorem query_eq (strict : Bool) (q : Query) (s : State) :
    effect (query strict q) s = EvalScopes.eval strict q s := by
  cases q with
  | receiver => rfl
  | identifier => exact load_eq _ _ _
  | compare left name =>
    rw [query,sequence,load_eq,EvalScopes.eval]
    cases EvalScopes.load s strict name <;> rfl

def emit : EvalTransfer.Compiler Query State := fun direct strict q =>
  .read fun caller => (enter 6 direct).bind fun _ =>
    (query strict q).bind fun v => (restore caller).bind fun _ => .done (.normal v)

theorem modeled : EvalTransfer.Models EvalScopes.engine emit := by
  intro direct strict q s
  change effect _ s = EvalScopes.evaluate direct strict q s
  rw [emit,effect,resume,enter_eq,EvalScopes.evaluate]
  dsimp only [Option.bind,Bind.bind]
  rw [sequence,query_eq]
  cases EvalScopes.eval strict q (s.enter 6 direct) <;> rfl

theorem receiver (s : State) (direct strict : Bool) :
    Trace (emit direct strict .receiver) s
      (.normal (if direct then s.receiver else EvalScopes.globalThis)) s :=
  trace_iff.mpr ((modeled _ _ _ _).trans (EvalScopes.receiver ..))

def invoke (caller : Bool) (kind : Route) (text : Text) : Code State V :=
  (load caller kind.binding).bind fun f => require (f = evaluator) <|
    (EvalTransfer.perform EvalScopes.engine emit true (kind.site caller)
      (.primitive (.text text))).bind fun
    | .normal v => .done v
    | _ => .blocked "expected a normal eval result"

theorem invoke_eq (caller : Bool) (kind : Route) (text : Text) (s : State) :
    effect (invoke caller kind text) s = EvalScopes.invoke s caller kind text := by
  rw [invoke,sequence,load_eq,EvalScopes.invoke]
  apply continue_eq
  rintro ⟨f,u⟩
  dsimp only
  rw [require_eq]
  apply continue_eq
  intro _
  rw [sequence,EvalTransfer.perform_eq modeled]
  apply continue_eq
  rintro ⟨out,t⟩
  cases out <;> rfl

theorem invoke_iff :
    Trace (invoke caller kind text) s v t ↔ EvalScopes.Applied s caller kind text v t := by
  rw [Trace,trace_iff,invoke_eq,EvalScopes.invoke_iff]

theorem restored (hit : Trace (invoke caller kind text) s v t) :
    t.chain = s.chain ∧ t.outer = s.outer ∧ t.receiver = s.receiver :=
  (invoke_iff.mp hit).restored

theorem inside (hit : Trace (invoke caller kind text) s v t) :
    ∃ d q u z, Trace (load caller kind.binding) s evaluator u ∧
      EvalScopes.decode text = some (.body d q) ∧ EvalScopes.Recovered text d q ∧
      Trace (query ((kind.site caller).strict d) q) (u.enter 6 kind.directCall) v z ∧
      Trace (restore u) z () t := by
  obtain ⟨d,q,u,z,call,dec,src,ran,rfl⟩ := (invoke_iff.mp hit).entry
  exact ⟨_,_,_,_,load_iff.mpr call,dec,src,trace_iff.mpr ((query_eq ..).trans ran),
    store_trace.mpr (restore_eq ..)⟩

end JsProof.Test262.EvalScopesComposition
