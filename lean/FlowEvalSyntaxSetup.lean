import FlowEvalTransfer
import FlowGeneratorMetaCreate
import FlowSeries
import Test262EvalSyntaxEnter

/-!
Outer declarations and callable object allocation precede all eval
attempts. The function's recorded text and role are checked against
the actual binding at call time. A local loop counter does not create
a global property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalSyntaxComposition
open Flow.Linear
open Values (Text)
open GeneratorMeta (V key num str)
open EvalSyntax (State Shell Counter Candidate)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t u : State} {caller : Bool} {k : Counter} {p : EvalSyntax.Task}
  {prog : EvalSyntax.Program} {tasks xs ys : List EvalSyntax.Task}


def world : Projection GeneratorMeta.World State :=
  projection State.world (fun s w => {s with world := w})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def set (x : String) (v : V) : Code State Unit :=
  modify fun s => s.set x v

def reserve (p : EvalSyntax.Task) : Code State Unit :=
  match p.site with
  | .named =>
    (world.lift id (GeneratorMetaComposition.fresh .ordinary
        {properties := GeneratorMeta.metadata "f" 0})).bind fun i =>
      (set "f" (.object i)).bind fun _ =>
        modify fun s => {s with routine := some (i,p.text)}
  | .target => set "value" .undef
  | .nested => (set "i" .undef).bind fun _ => set "j" .undef
  | _ => .done ()

theorem reserve_eq (p : EvalSyntax.Task) (s : State) :
    store (reserve p) s = some (s.reserve p) := by
  rw [reserve,State.reserve]
  cases p.site <;> rfl

def declarations := Flow.Series.compile reserve

theorem declarations_eq (tasks : List EvalSyntax.Task) (s : State) :
    store (declarations tasks) s = some (tasks.foldl State.reserve s) := by
  induction tasks generalizing s with
  | nil => rfl
  | cons p tasks ih =>
    change store ((reserve p).bind fun _ => declarations tasks) s = _
    rw [store_prefix (reserve_eq ..),ih];rfl

theorem split_declarations : Trace (declarations (xs ++ ys)) s () t ↔
    ∃ u, Trace (declarations xs) s () u ∧ Trace (declarations ys) u () t :=
  Flow.Series.trace_append

def setup (p : EvalSyntax.Program) : Code State Unit :=
  (if p.x then set "x" .undef else (.done () : Code State Unit)).bind fun _ =>
    declarations p.tasks

theorem setup_eq (p : EvalSyntax.Program) : store (setup p) {} = some p.start := by
  rw [setup,EvalSyntax.Program.start]
  cases p.x
  · exact declarations_eq _ {}
  · exact declarations_eq _ (({} : State).set "x" .undef)

def available (p : EvalSyntax.Task) : Code State Bool :=
  if p.site = .named then
    .read fun s => match s.routine with
      | none => .done false
      | some (id,body) => .read fun t =>
        .done (decide (t.global.own (key "f") = some (.data (.object id) true true false)) &&
          (t.world.role id).callable && decide (body = p.text))
  else .done true

theorem available_eq (p : EvalSyntax.Task) (s : State) :
    effect (available p) s = some (EvalSyntax.available s p,s) := by
  rw [available,EvalSyntax.available];unfold EvalSyntax.callable
  by_cases name : p.site = .named
  · rw [ite_eq_left name,ite_eq_left name,effect]
    cases s.routine <;> rfl
  · rw [ite_eq_right name,ite_eq_right name];rfl

theorem declared (s : State) (direct : Bool) (text : Text) :
    let p : EvalSyntax.Task := ⟨.named,direct,text⟩
    Trace ((reserve p).bind fun _ => available p) s true (s.reserve p) := by
  dsimp only
  rw [Trace,trace_iff,resume,reserve_eq]
  dsimp only [Option.bind,Bind.bind]
  rw [available_eq,EvalSyntax.available,ite_eq_left rfl,EvalSyntax.declared]

end JsProof.Test262.EvalSyntaxComposition
