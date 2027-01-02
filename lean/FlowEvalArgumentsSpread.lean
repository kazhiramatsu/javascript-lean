import FlowEvalArgumentsEnter
import FlowClassSpreadCollect
import FlowLinearIsolate
import Test262EvalArguments

/-!
Each spread uses the shared spread VM. It observes one final done record without reading its value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalArgumentsComposition
open Flow.Linear
open AnnexEvalComposition (Trace then_iff bind_iff done_iff unique)
open Values (Text)
open GeneratorMeta (V num)
open Objects.CallSequence (Argument)
open EvalArguments (Answer)
variable {S P : Type} {s t u : Objects.Heap S} {pre vs : List V}
  {args tail : List (Argument S)} {out : Objects.Completion (List V)}
  {strings strict : Bool}
open EvalArguments (Frame Store Inputs text cursorOps stepped)
variable {h w z : Store} {p : EvalArguments.Program} {a : Inputs}

def spread (xs : List Text) : Arg Frame := .read fun h =>
  (isolate (⟨xs,h.extra.calls,h.extra.reads⟩ : EvalArguments.Cursor)
    (Flow.Iteration.spread cursorOps (xs.length+1))).bind fun
  | ((.exhausted,items),r) =>
    .write {h with extra := {h.extra with calls := r.calls, reads := r.reads}}
      (.done (.normal items))
  | _ => .blocked "unexpected cursor result"

theorem counts (h : Store) (xs : List Text) :
    effect (spread xs) h = some (.normal (xs.map text),stepped h xs) := by
  rw [spread,effect,sequence,isolate_eq,Flow.Iteration.spread_effect,EvalArguments.full]
  rfl

theorem spread_eq (xs h) : effect (spread xs) h = EvalArguments.spread xs h := by
  rw [counts,EvalArguments.spreadRuns]

def single (x : Text) : Arg Frame := .done (.normal [text x])

theorem single_eq (x h) : effect (single x) h = EvalArguments.argument x h := rfl

def forms : Inputs → List (Arg Frame)
  | .leading x => [spread [],single x]
  | .trailing x => [single x,spread []]
  | .pair x y => [spread [x,y]]

theorem forms_eq (a : Inputs) : Models (forms a) a.args := by
  cases a with
  | leading x => exact .cons (spread_eq []) (.cons (single_eq x) .nil)
  | trailing x => exact .cons (single_eq x) (.cons (spread_eq []) .nil)
  | pair x y => exact .cons (spread_eq [x,y]) .nil

theorem ordered (h a) : Trace (collect [] (forms a)) h
    (.normal (text a.first :: a.more.map text)) (stepped h a.stream) :=
  (collect_iff (forms_eq a)).mpr (EvalArguments.argumentOrder h a)

end JsProof.Test262.EvalArgumentsComposition
