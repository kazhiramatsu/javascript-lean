import FlowClassRegExpExpected
import FlowClassLineage

/-! Pairwise observations are ordinary property reads, in left-to-right
    order. The instance test performs its own constructor lookup and
    walks the actual result's prototype chain. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpArray.ArrayFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open StringScripts (World)
open StringScripts.StringFlow (Code V get get_effect fires fire)
open Flow.Linear (Confirms expectTrue effect_of_implements)
open RegExpMatch.AccessFlow (path path_effect resolves load load_effect assign assign_effect assigned)
open RegExpCursor.CursorFlow (ArrayResult prepare prepare_effect prepared request request_effect
  request_iff origin)
open RegExpCursor (Context)
open RegExpUnit (indexKey inputKey)

open RegExpExecArguments (read Saw)
open RegExpOperand (member arrayChain)

def compareAt (p : Pair) (k : Key) : Code Unit :=
  (load p.actual k).bind fun
  | .primitive left => (load p.expected k).bind fun
    | .primitive right => expectTrue (Harness.same left right)
    | _ => .blocked "expected primitive property"
  | _ => .blocked "actual primitive property"

theorem compare_effect (p k h) : Confirms h (compareAt p k) (compare h p k) := by
  rw [Confirms,compareAt,sequence,load_effect,compare]
  cases left : StringMutation.read h p.actual k with
  | none => rfl
  | some pair =>
    rcases pair with ⟨(d|_|_),t⟩ <;> try rfl
    have saved := RegExpExecReuse.preserved left
    subst t
    rw [Option.bind_eq_bind,Option.bind_some]
    change effect ((load p.expected k).bind _) h = _
    rw [sequence,load_effect]
    change _ = if (match StringMutation.read h p.expected k with
      | some (.primitive v,_) => Harness.same d v | _ => false) then some ((),h) else none
    cases right : StringMutation.read h p.expected k with
    | none => rfl
    | some pair =>
      rcases pair with ⟨(v|_|_),u⟩ <;> try rfl
      have saved := RegExpExecReuse.preserved right
      subst u
      exact Confirms.test _ _

theorem compared_iff {h p k} : compare h p k = true ↔ Compared h p k := by
  refine ⟨compared,?_⟩
  rintro ⟨d,v,left,right,same⟩
  rw [compare,StringMutation.read_iff.mpr left]
  dsimp only
  rw [StringMutation.read_iff.mpr right]
  exact same

def sample (i : ObjectId) (k : Key) (expected : Datum) : Code Unit :=
  (load i k).bind fun
  | .primitive d => expectTrue (Harness.same d expected)
  | _ => .blocked "expected primitive"

theorem sample_effect (i k d h) : Confirms h (sample i k d) (read h i k d) := by
  rw [Confirms,sample,sequence,load_effect,RegExpExecArguments.read]
  cases eq : StringMutation.read h i k with
  | none => rfl
  | some pair =>
    rcases pair with ⟨(v|_|_),t⟩ <;> try rfl
    have saved := RegExpExecReuse.preserved eq
    subst t
    exact Confirms.test _ _

theorem saw_iff {h i k d} : read h i k d = true ↔ Saw h i k d := by
  refine ⟨RegExpExecArguments.saw,?_⟩
  rintro ⟨v,hit,same⟩
  rw [RegExpExecArguments.read,StringMutation.read_iff.mpr hit]
  exact same

def instancePlan (p : Pair) : Option Bool → Code Unit
  | none => .done ()
  | some b => (path arrayChain).bind fun _ =>
    (Flow.PrototypeGraph.contains p.actual 1).bind fun hit => expectTrue (decide (hit = b))

theorem instance_effect (p b h) : Confirms h (instancePlan p b) (instanceCheck h p b) := by
  cases b with
  | none => rfl
  | some b =>
    rw [Confirms,instancePlan,(path_effect _ _).thenDo,instanceCheck,member]
    cases RegExpMatch.resolve h arrayChain
    · rfl
    rw [ite_eq_left rfl,Bool.true_and]
    rw [sequence,Flow.PrototypeGraph.contains_effect]
    cases Lineage.contains h p.actual 1 with
    | none => rfl
    | some hit =>
      cases b <;> cases hit <;> rfl

theorem instance_iff {h} {p : Pair} {b} (hit : ArrayResult h p.actual) :
    instanceCheck h p b = true ↔ instanceSeen h p b := by
  cases b with
  | none => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | some b =>
    refine ⟨RegExpOperand.instance_checked,?_⟩
    rintro ⟨path,seen⟩
    have present := RegExpCursor.CursorFlow.inherited hit
    have exactBrand := seen.mpr ((Lineage.contains_iff present).mp rfl)
    rw [instanceCheck,member,resolves.mpr path,present,exactBrand]
    rfl

end JsProof.Test262.RegExpArray.ArrayFlow
