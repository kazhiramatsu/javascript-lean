import FlowClassStringPatternTable
import Test262StringPatternCursor

/-! Read the inherited lastIndexOf with a primitive receiver before
    calculating a last occurrence and the optional increment. A fixed
    position or a length observation needs no property traversal. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternCursor.CursorFlow
open Objects
open Values (Text Number)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Linear.Query (Reads)
open StringScripts (World getter)
open StringScripts.StringFlow (Code V fire fires)
open StringPatternValues (Table Read last)
open StringPatternValues.ValueFlow (last_iff table table_iff read_exact commands rows_iff run_exact)
open RegExpExec (lastKey)
open RegExpMatch.AccessFlow (assign assign_effect assigned)

def select (s : Text) : Position → Code Unit
  | .last .. =>
    (Flow.OrdinaryAccess.get fire StringPattern.stringProto (PrimitiveHome.key "lastIndexOf")
      (.primitive (.text s)) 3).bind fun
      | .normal (.object i) => expectTrue (i == lastId)
      | _ => .blocked "missing lastIndexOf"
  | _ => .done ()

theorem select_effect (s h pos) :
    effect (select s pos) h = (method h s pos).map Flow.Linear.Commands.receipt := by
  cases pos with
  | fixed | length => rfl
  | last q b =>
    rw [select,method]
    apply Flow.Linear.Gate.value (Flow.Linear.effect_of_implements
      (Flow.OrdinaryAccess.get_iff fires _ _ _ _) h)
    rintro ((_ | i | _) | _ | _) t <;> try rfl
    dsimp only
    cases i == lastId <;> rfl

def position (s : Text) : Position → Code Nat
  | .fixed n => .done n
  | .length => .done s.length
  | .last q next => fetch (last s q) fun i => .done (increment next i)

theorem position_effect (s pos h) :
    Reads h (position s pos) (eval s pos) := by
  cases pos with
  | length | fixed => rfl
  | last q next =>
    rw [position,eval]
    cases last s q <;> rfl

theorem eval_exact {s pos n} : eval s pos = some n ↔ Evaluated s pos n := by
  refine ⟨evaluated,?_⟩
  intro seen
  cases seen with
  | length | fixed => rfl
  | last _ found => rw [eval,last_iff.mpr found]; rfl

theorem position_iff {s pos h n t} :
    Flow.Runs machine (position s pos) h n t ↔ Evaluated s pos n ∧ t = h := by
  rw [← eval_exact]
  exact Flow.VM.execution_iff.symm.trans (position_effect s pos h).trace

theorem observe_iff {h i n} : observe h i n = true ↔ Read h i lastKey (indexValue n) :=
  ⟨observed,fun read => decide_eq_true (read_exact.mpr read)⟩

def sample (i : ObjectId) (n : Nat) : Code Unit :=
  RegExpMatch.AccessFlow.check ⟨i,lastKey,indexValue n⟩

theorem sample_iff {i n h t} :
    Flow.Runs machine (sample i n) h () t ↔ Read h i lastKey (indexValue n) ∧ t = h := by
  rw [sample,(RegExpMatch.AccessFlow.check_effect ..).run,RegExpMatch.AccessFlow.checked]
  rfl

end JsProof.Test262.StringPatternCursor.CursorFlow
