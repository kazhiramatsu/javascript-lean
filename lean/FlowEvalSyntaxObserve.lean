import FlowEvalSyntaxProtect

/-!
Recover a matching SyntaxError by constructor identity for helper
assertions and the actual prototype walk for instanceof. The restoration
of a local loop variable is separate from retaining global writes.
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
open EvalSyntax (State Shell Counter Event Candidate)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t u : State} {caller : Bool} {e : Event} {k : Counter} {p : EvalSyntax.Task}
  {prog : EvalSyntax.Program} {tasks xs ys : List EvalSyntax.Task} {es : List Event}


def inspect (helper : Bool) (id : Nat) : Code State Bool :=
  if helper then .read fun s => .done
    (match Objects.get GeneratorMeta.poisonCall s.world.heap id (key "constructor") (.object id) 12 with
    | some (.normal (.object 0),_) => true
    | _ => false)
  else .read fun s => .done (decide (s.world.instanceTest (.object id) 0 = some true))

theorem inspect_eq (helper : Bool) (id : Nat) (s : State) :
    effect (inspect helper id) s = some (EvalSyntax.seen helper s id,s) := by
  cases helper <;> rfl

theorem inspect_iff {helper id} : Trace (inspect helper id) s true t ↔
    EvalSyntax.Accepted helper s id ∧ s = t := by
  rw [Trace,trace_iff,inspect_eq,Option.some.injEq,Prod.mk.injEq,EvalSyntax.seen_iff]

def finish (p : EvalSyntax.Task) (localI : V) : Reply → Code State Event
  | .normal _ => .blocked "missing SyntaxError"
  | .thrown e => (inspect p.site.throwsCheck e.error).bind fun ok =>
    insist ok (.read fun t => .write {t with localI} (.done e))

def step (p : EvalSyntax.Task) : Code State Event :=
  .read fun s => (available p).bind fun ok =>
    insist ok ((protect p.site (attempt p.text)).bind (finish p s.localI))

theorem step_eq (p : EvalSyntax.Task) (s : State) :
    effect (step p) s = EvalSyntax.step s p := by
  rw [step,effect,sequence,available_eq,EvalSyntax.step]
  dsimp only [Option.bind,Bind.bind]
  cases EvalSyntax.available s p with
  | false => rfl
  | true =>
    rw [Flow.Linear.test,sequence,protect_eq]
    cases EvalSyntax.diagnose p.text with
    | none => rfl
    | some q =>
      dsimp only [Option.map,Option.bind,Bind.bind,guard,ite_true,finish]
      rw [sequence,inspect_eq]
      dsimp only [Option.bind,Bind.bind]
      cases EvalSyntax.seen p.site.throwsCheck (p.site.before s).raised (p.site.before s).error <;> rfl

theorem step_iff (caller : Bool) :
    Trace (step p) s e t ↔ EvalSyntax.Checked caller s p e t := by
  rw [Trace,trace_iff,step_eq,EvalSyntax.step_iff caller]

theorem local_restored (h : Trace (step p) s e t) :
    t.localI = s.localI ∧ t.global = (p.site.before s).global := by
  have kept := ((step_iff false).mp h).preserved
  exact ⟨kept.2.1,kept.1⟩

theorem no_assignment (h : Trace (step p) s e t) (target : p.site = .target) :
    t.global = s.global :=
  ((step_iff false).mp h).beforeAssignment target

theorem no_updates (h : Trace (step p) s e t) (nested : p.site = .nested) :
    t.global.own (key "i") = some (.data (num 0) true true false) ∧
    t.global.own (key "j") = some (.data (num 0) true true false) :=
  ((step_iff false).mp h).globalLoop nested

end JsProof.Test262.EvalSyntaxComposition
