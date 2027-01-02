import FlowClassicForCountSum
import FlowForOfCleanup
import FlowSparseArrayLiteral
import FlowAnnexIterationPull
import Test262ClassicForCountDestructure

/-!
Supply the binding from a fresh literal and perform a single iterator
step. Closing an unexhausted pattern looks up return once even though
the array has only one element. The loop copies the bound cell before
the assignment and the break carries its value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForCountComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Execution execution_iff finishAt finish_iff Simulation)
open ForOf (Exit Fault Scalar)
open ForOf.Lexical (Answer num)
open ClassicForCells (Cell)
open ClassicForCount (current result total)
variable {x z n k limit : Nat} {fixed : Bool} {labels : List String}


open ClassicForCount (Current cleanup one singleEnd outer observed)
open ForOf.Sparse (realm)
open ForOfComposition (Closing Implements close close_iff)
open ForOf.Lexical (Atom undefinedText)

def hooks : Closing (Nat × Nat) where
  get := .read fun s => .write (s.1+1,s.2) (.done .absent)
  call := .read fun s => .write (s.1,s.2+1) (.done .object)

theorem hook_model : Implements hooks cleanup := ⟨fun _ => rfl,fun _ => rfl⟩

def bindFirst (v : Atom) : Code Current (Nat × Nat) :=
  (SparseArray.literal (some 1) [some v]).bind fun obj =>
    (isolate (realm obj) (AnnexIteration.pull .direct obj 0)).bind fun pair =>
      match pair.1 with
      | .value value =>
        .read fun s => .write {s with cell := .start none false value} (
          (isolate (0,0) (close hooks (.normal none))).bind fun r =>
            match r.1 with
            | .normal _ => .done r.2
            | _ => .blocked "abrupt close")
      | _ => .blocked "missing first element"

theorem bind_eq (v : Atom) (s : Current) :
    effect (bindFirst v) s = some ((1,0),{s with cell := .start none false v}) := by
  have ready := ClassicForCount.pull v
  have closeOk : Trace (close hooks (.normal none)) (0,0) (.normal none) (1,0) :=
    (close_iff hook_model).mpr rfl
  rw [bindFirst,sequence,SparseArray.literal_eq]
  rw [show Objects.Arrays.literal (some 1) [some v] = some (one v) from ready.1]
  dsimp only [Option.map,Bind.bind,Option.bind]
  rw [sequence,isolate_eq,AnnexIteration.pull_eq,ready.2.computes]
  dsimp only [Option.map,Bind.bind,Option.bind,effect]
  rw [sequence,isolate_eq,trace_iff.mp closeOk];rfl

def breakLoop (v : Nat) : Actions Current where
  init := .done (.ok ())
  copy := clone Current.cell (fun s c => {s with cell := c})
  test := .done (.ok (.primitive (.flag true)))
  body := .read fun s => checked s.cell v (
    .write {s with assigned := .num v}
      (.done ((Exit.stop none none).fill (some (.num v)))))
  increment := .done (.ok ())

theorem break_run (v : Nat) :
    Execution (breakLoop v) [] 1 (outer v) (singleEnd v) := by
  rw [Execution,Flow.LinearRecurrence.start_iff]
  let mid : Current := ⟨(outer v).cell.copy,.undef⟩
  refine ⟨.inr .undef,mid,rfl,.next ?_ .done⟩
  change effect ((breakLoop v).body.bind
    (ClassicForComposition.after (breakLoop v) [] .undef)) mid = _
  rw [sequence]
  have ok : effect (breakLoop v).body mid =
      some ((singleEnd v).exit,(singleEnd v).state) := by
    dsimp only [breakLoop,effect]
    rw [checked_eq _ (show mid.cell.value = num v from rfl)];rfl
  rw [ok];rfl

def restored : Code Current (List Answer) :=
  .read fun s =>
    (LexicalInitComposition.resolve s.cell.parent).bind fun
      | none => .done [.normal undefinedText,.normal (.primitive s.assigned.datum)]
      | some _ => .blocked "unrestored scope"

def patternRun (v : Nat) : Code Current ((Nat × Nat) × Exit × List Answer) :=
  (bindFirst (num v)).bind fun counts =>
    (finishAt (breakLoop v) [] 1).bind fun out =>
      restored.bind fun values => .done (counts,out.2.finish,values)

theorem pattern_iff {v : Nat} {wants : List Answer} :
    Trace (patternRun v) (outer 0) ((1,0),.normal (some (.num v)),wants)
      (singleEnd v).state ↔ observed v = wants := by
  rw [Trace,trace_iff,patternRun,sequence,bind_eq]
  dsimp only [Bind.bind,Option.bind]
  change effect ((finishAt (breakLoop v) [] 1).bind _) (outer v) = _ ↔ _
  rw [sequence,trace_iff.mp (finish_iff.mpr (break_run v))]
  change some (((1,0),Exit.normal (some (.num v)),observed v),(singleEnd v).state) = _ ↔ _
  rw [Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq,Prod.mk.injEq,
    and_iff_right rfl,and_iff_right rfl,and_iff_left rfl,Prod.mk.injEq,and_iff_right rfl]

end JsProof.Test262.ClassicForCountComposition
