import FlowClassicForCellsEvalLoop
import FlowSparseArrayLiteral
import Test262ClassicForCellsEvalObserve

/-!
Resolve each global through the stored closure and its current lexical
memory. Build the dense return array and read each indexed descriptor
without calling the receiver's inherited methods.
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


open ClassicForCellsEval (memory atSite fields element three tripleSlots)
open ClassicForCellsComposition (invoke invoke_eq)
open Objects.Assign (indexKey)

def read (which : Site) (v : Scalar) : Code World (Option Answer) :=
  .read fun s => invoke which s.envs ForOf.Lexical.globals (memory v)

theorem read_eq (which : Site) (v : Scalar) (s : World) :
    effect (read which v) s = some (atSite s which v,s) := by
  rw [read,effect,invoke_eq]
  cases which <;> rfl

def array (which : Site) : Code World Objects.Object :=
  .read fun s =>
    (read which s.vars.x).bind fun
      | some (.normal x) => (read which s.vars.y).bind fun
        | some (.normal y) => (read which s.vars.z).bind fun
          | some (.normal z) => SparseArray.literal (some 1) (tripleSlots x y z)
          | _ => .blocked "missing z"
        | _ => .blocked "missing y"
      | _ => .blocked "missing x"

theorem array_eq (which : Site) (s : World) :
    effect (array which) s = (fields s which).map fun o => (o,s) := by
  rw [array,effect,sequence,read_eq,fields]
  cases atSite s which s.vars.x with
  | none => rfl
  | some x =>
    cases x with
    | normal x =>
      dsimp only [Bind.bind,Option.bind]
      rw [sequence,read_eq]
      cases atSite s which s.vars.y with
      | none => rfl
      | some y =>
        cases y with
        | normal y =>
          dsimp only [Bind.bind,Option.bind]
          rw [sequence,read_eq]
          cases atSite s which s.vars.z with
          | none => rfl
          | some z =>
            cases z with
            | normal z => exact SparseArray.literal_eq ..
            | _ => rfl
        | _ => rfl
    | _ => rfl

def entry (which : Site) (i : Nat) : Code World (Option Answer) :=
  .read fun s => (snapshot s (array which)).bind fun
    | none => .done none
    | some (o,_) => match o.own (indexKey i) with
      | some (.data v _ _ _) => .done (some (.normal v))
      | _ => .done none

theorem entry_eq (which : Site) (i : Nat) (s : World) :
    effect (entry which i) s = some (element s which i,s) := by
  rw [entry,effect,sequence,snapshot_eq,array_eq,element]
  cases fields s which with
  | none => rfl
  | some o =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    cases o.own (indexKey i) with
    | none => rfl
    | some d => cases d <;> rfl

def entries (which : Site) : Code World (List (Option Answer)) :=
  Flow.Events.compile (entry which) [0,1,2]

theorem entries_eq (which : Site) (s : World) :
    effect (entries which) s = some (three s which,s) :=
  ClassicForCellsComposition.responses (read := fun s i => element s which i) (entry_eq which)
    [0,1,2] s

end JsProof.Test262.ClassicForCellsEvalComposition
