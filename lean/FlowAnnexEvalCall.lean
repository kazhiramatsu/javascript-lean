import FlowAnnexEvalSeries
import Test262AnnexEvalRun

/-!
Only direct eval in a procedure has its own variable frame in these
scripts. The two global routes start from the same projected environment.
A procedure releases its locals after computing the inner completion.
The observed result remains available to subsequent outer statements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexEvalComposition
open Objects Flow.Linear
open GeneratorMeta (num str key)
open AnnexEval (V State Home Name Route Slot Literal Probe Command Block Test Source)
variable {p : AnnexEval.Program} {home : Home} {flag strict : Bool} {x : Name} {v : V}
  {i : ObjectId} {s t u : State} {b : Literal} {block : Block} {q : Probe} {cmd : Command}
  {cs xs ys : AnnexEval.Code} {names : List Name}
  {prior value : Option V} {route : Route}


def setup : Option Slot → Plan Unit
  | none => .done ()
  | some x => globals.lift id (declare (key x.spelling) false)

theorem setup_eq (snapshot : Option Slot) :
    store (setup snapshot) {} = AnnexEval.setup snapshot := by
  cases snapshot with
  | none => rfl
  | some x =>
    rw [setup,lift_store,declare_eq,AnnexEval.setup]
    dsimp only [globals,projection]
    cases LexicalDynamic.declare {} (key x.spelling) false <;> rfl

def returned (route : Route) (v : Option V) : Plan V :=
  match route with
  | .procedure => .read fun s => .write {s with locals := {}} (.done .undef)
  | .direct | .indirect => .done (v.getD .undef)

theorem returned_eq (route : Route) (value : Option V) (s : State) :
    effect (returned route value) s = some (AnnexEval.returned route (value,s)) := by
  cases route <;> rfl

def callEval (route : Route) (cs : AnnexEval.Code) : Plan V :=
  (instantiate route.home true cs).bind fun _ =>
    (run route.home cs none).bind (returned route)

theorem call_eq (route : Route) (cs : AnnexEval.Code) (s : State) :
    effect (callEval route cs) s = AnnexEval.callEval route cs s := by
  rw [callEval,resume,instantiate_eq,AnnexEval.callEval]
  apply continue_eq
  intro mid
  rw [sequence,run_eq]
  apply continue_eq
  rintro ⟨v,t⟩
  exact returned_eq route v t

theorem call_iff :
    Trace (callEval route cs) s v t ↔ AnnexEval.Evaluated route cs s (v,t) := by
  rw [Trace,trace_iff,call_eq,AnnexEval.eval_iff]

theorem released (done : Trace (callEval .procedure cs) s v t) :
    v = .undef ∧ t.locals = {} ∧
    ∃ u value after, Trace (instantiate .caller true cs) s () u ∧
      Trace (run .caller cs none) u value after ∧
      t = {after with locals := {}} := by
  obtain ⟨u,first,rest⟩ := then_iff.mp done
  obtain ⟨value,after,body,last⟩ := bind_iff.mp rest
  rw [Trace,trace_iff,returned_eq,Option.some.injEq] at last
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj last
  exact ⟨rfl,rfl,u,value,after,first,body,rfl⟩

theorem global_call :
    Trace (callEval .direct cs) s v t ↔ Trace (callEval .indirect cs) s v t :=
  Iff.rfl

def execute (p : AnnexEval.Program) : Plan (Option V) :=
  (setup p.script.snapshot).bind fun _ =>
    (instantiate .global false (p.script.prior ++ p.script.following)).bind fun _ =>
      (run .global p.script.prior none).bind fun _ =>
        (callEval p.script.route p.body).bind fun completion =>
          run .global p.script.following (some completion)

theorem execute_eq (p : AnnexEval.Program) : effect (execute p) {} = AnnexEval.execute p := by
  rw [execute,resume,setup_eq,AnnexEval.execute]
  apply continue_eq
  intro s
  rw [resume,instantiate_eq]
  apply continue_eq
  intro t
  rw [sequence,run_eq]
  apply continue_eq
  intro start
  rw [sequence,call_eq]
  apply continue_eq
  intro out
  exact run_eq ..

theorem execute_iff :
    Trace (execute p) {} value s ↔ AnnexEval.Execution p (value,s) := by
  rw [Trace,trace_iff,execute_eq,AnnexEval.execute_iff]

end JsProof.Test262.AnnexEvalComposition
