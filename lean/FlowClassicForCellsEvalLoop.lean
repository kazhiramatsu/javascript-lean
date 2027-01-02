import FlowClassicForEmptyCell
import FlowClassicForCellsHistory
import Test262ClassicForCellsEvalRun

/-!
Sloppy direct eval writes the pre-existing Script-owned global property.
A false test skips both the eval and capture, preserving the environment
seen on the preceding true test.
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


def capture (site : Site) : Code World Unit :=
  .read fun s => .write {s with envs := (site,global)::s.envs, log := s.log ++ [.capture site s.vars]} (.done ())

def declare (old : Scalar) (n : Nat) : Code World Scalar :=
  let saved : ClassicForEmpty.Store := ⟨.own false old,none⟩
  (isolate saved ((ClassicForEmptyComposition.put false (.num n)).bind fun _ =>
    ClassicForEmptyComposition.load)).bind fun pair => .done pair.1

theorem declare_eq (old : Scalar) (n : Nat) (s : World) :
    effect (declare old n) s = some (ClassicForCellsEval.replace old n,s) := rfl

def change (first : Bool) (n : Nat) : Code World Unit :=
  .read fun s =>
    (declare (if first then s.vars.x else s.vars.y) n).bind fun v =>
    let vars := if first then {s.vars with x := v} else {s.vars with y := v}
    let tag := if first then Event.declareX else .declareY
    .write {s with vars, log := s.log ++ [tag]} (.done ())

def initial : Plan → Code World Unit
  | .head x => change true x
  | .body .. => .done ()

def guardValue (p : Plan) : Code World (Except Fault Objects.Value) :=
  .read fun s => if s.live then
    let before : Code World Unit := match p with
      | .head .. => .done ()
      | .body x _ _ => change true x
    before.bind fun _ => (capture .test).bind fun _ => .done (.ok (.object 0))
  else .done (.ok (flag false))

def disable : Code World Unit :=
  .read fun s => .write {s with live := false,log := s.log ++ [.disable]} (.done ())

def body : Plan → Code World Exit
  | .head .. =>
    (capture .body).bind fun _ => disable.bind fun _ => .done (.normal (some (.bool false)))
  | .body _ _ z =>
    .read fun s => .write {s with vars := {s.vars with z := .num z}, log := s.log ++ [.setZ]} (
      (capture .body).bind fun _ => disable.bind fun _ => .read fun t =>
      (ClassicForCellsComposition.find .body t.envs).bind fun aux =>
        .write {t with aux} (.done (.normal none)))

def update : Plan → Code World Unit
  | .head .. => capture .update
  | .body _ y _ => (change false y).bind fun _ => capture .update

def machine (p : Plan) : Actions World where
  init := (initial p).bind fun _ => .done (.ok ())
  copy := .done (.ok ())
  test := guardValue p
  body := body p
  increment := (update p).bind fun _ => .done (.ok ())

theorem models (p : Plan) : Models (machine p) (ClassicForCellsEval.loop p) := by
  constructor
  · intro s; cases p <;> rfl
  · intro s; rfl
  · intro s
    dsimp only [machine,ClassicForCellsEval.loop,guardValue,ClassicForCellsEval.test,effect]
    cases s.live <;> cases p <;> rfl
  · intro s; cases p <;> rfl
  · intro s; cases p <;> rfl

theorem launched : Execution (machine plan) [] n s r ↔
    ClassicFor.Execution (ClassicForCellsEval.loop plan) [] n s r :=
  execution_iff (models plan)

def run (p : Plan) : Code World ClassicForComposition.Answer :=
  (capture .before).bind fun _ => finishAt (machine p) [] 2

theorem run_eq (p : Plan) : effect (run p) {} =
    some (((result p).phase,(result p).exit),(result p).state) := by
  rw [run,sequence]
  exact trace_iff.mp (finish_iff.mpr (launched.mpr (ClassicForCellsEval.execution p)))

end JsProof.Test262.ClassicForCellsEvalComposition
