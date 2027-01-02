import FlowClassicForCellsEvalArray

/-!
Assignments following the loop replace only the global values.
Then invoke every retained closure, preserving the loop's event log.
The expected list is absent from the executable plan.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForCellsEvalComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForCellsEval renaming State → World
open ClassicForCellsEval (Plan Triple Event start result global)
open ClassicForComposition (Actions Models Execution execution_iff finishAt finish_iff)
open ClassicForCells (Site flag)
open ForOf (Scalar Exit Fault)
open ForOf.Lexical (Answer Atom)
variable {plan : Plan} {s t : World} {r : ClassicFor.Final World} {n : Nat}


open ClassicForCellsEval (restore calls answers cellSites three)
open ClassicForCellsComposition (responses)

def inspect : Plan → Code World (List (Option Answer))
  | .head .. => .read fun s =>
    Flow.Events.compile (fun which => read which s.vars.x) (cellSites ++ [.outside])
  | .body .. =>
    (Flow.Events.compile entries cellSites).bind fun rows => .done rows.flatten

theorem inspect_eq (p : Plan) (v : Triple) :
    effect (inspect p) (restore p v) = some (calls p v,restore p v) := by
  cases p with
  | head x =>
    let s := restore (.head x) v
    rw [inspect,effect,responses
      (read := fun s' site => ClassicForCellsEval.atSite s' site s.vars.x)
      (fun site t => read_eq site s.vars.x t)]
    rfl
  | body x y z =>
    rw [inspect,sequence,responses (read := three) entries_eq]
    rfl

def assign (v : Triple) : Code World Unit :=
  .read fun a => .write {a with vars := {a.vars with x := v.x}} <|
  .read fun b => .write {b with vars := {b.vars with y := v.y}} <|
  .read fun c => .write {c with vars := {c.vars with z := v.z}} (.done ())

def observe (p : Plan) (v : Triple) :
    Code World (ClassicForComposition.Answer × List (Option Answer)) :=
  (run p).bind fun out => (assign v).bind fun _ =>
    (inspect p).bind fun log => .done (out,log)

theorem observe_eq (p : Plan) (v : Triple) :
    effect (observe p v) {} =
      some ((((result p).phase,(result p).exit),calls p v),restore p v) := by
  rw [observe,sequence,run_eq]
  dsimp only [Bind.bind,Option.bind]
  have done : effect (assign v) (result p).state = some ((),restore p v) := rfl
  rw [sequence,done]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,inspect_eq]
  rfl

theorem reflects {xs ys : List Answer} (same : xs.map some = ys.map some) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> cases same; rfl
  | cons x xs ih =>
    cases ys with
    | nil => cases same
    | cons y ys =>
      rw [List.map_cons,List.map_cons,List.cons.injEq,Option.some.injEq] at same
      rw [same.1,ih same.2]

theorem observe_iff {p : Plan} {v : Triple} {expected : List Answer} :
    Trace (observe p v) {} (((result p).phase,(result p).exit),expected.map some)
      (restore p v) ↔ answers p v = expected := by
  rw [Trace,trace_iff,observe_eq,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq,
    and_iff_right rfl,and_iff_left rfl,ClassicForCellsEval.late]
  exact ⟨reflects,congrArg (List.map some)⟩

end JsProof.Test262.ClassicForCellsEvalComposition
