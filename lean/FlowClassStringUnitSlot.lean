import FlowClassStringUnitInput
import FlowClassOrdinaryGet

/-! A successful slot read identifies the actual cell value without
    invoking an accessor. The converse holds for every callback,
    including callbacks that throw or change the heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.StringUnits.UnitFlow
open Values (Text Number)
open GeneratorMeta (V key)
open Objects (Heap ObjectId)
open Objects.Strings.Series (fromCode single addition Sum)
open Objects.Assign (indexKey)
open Flow.Linear (effect sequence machine insist fetch expectTrue Confirms)
open Flow.Linear.Query (Reads)
open AccessorCatalogue (realm callable)

open Flow.OrdinaryAccess (Dispatcher Dispatches get)
def refuse : Objects.Calls Unit := fun _ _ _ h => (.typeError,h)
def reject : Dispatcher Unit Empty Empty := fun _ _ _ => .done .typeError

theorem dispatch : Dispatches machine reject refuse :=
  fun _ _ _ => Flow.Effect.Implements.done _

theorem inert {h id i v t}
    (ran : Objects.Get refuse h id (indexKey i) (.object id) 1 (.normal v,t)) :
    DenseRead h id i v ∧ t = h := by
  obtain ⟨a,path,read⟩ := ran
  have inertRead {d} (ok : Objects.Read refuse h (.object id) d (.normal v,t)) :
      t = h ∧ ∀ f, Objects.Read f h (.object id) d (.normal v,h) := by
    cases ok with
    | absent => exact ⟨rfl,fun _ => .absent⟩
    | data => exact ⟨rfl,fun _ => .data⟩
    | missing => exact ⟨rfl,fun _ => .missing⟩
  obtain ⟨same,reads⟩ := inertRead read
  exact ⟨fun cb => ⟨a,path,reads cb⟩,same⟩

def slot (id i : Nat) (v : V) : Code Unit :=
  (get reject id (indexKey i) (.object id) 1).bind fun observed =>
    expectTrue (decide (observed = .normal v))

theorem slot_iff {h t id i v} :
    Flow.Runs machine (slot id i v) h () t ↔ DenseRead h id i v ∧ t = h := by
  rw [slot,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨w,u,access,check⟩
    obtain ⟨eq,rfl⟩ := (Confirms.test _ _).run.mp check
    cases of_decide_eq_true eq
    exact inert (Objects.get_iff.mpr ((Flow.OrdinaryAccess.get_iff dispatch _ _ _ _).mp access))
  rintro ⟨all,rfl⟩
  exact ⟨_,_,(Flow.OrdinaryAccess.get_iff dispatch _ _ _ _).mpr
    (Objects.get_iff.mp (all refuse)), (Confirms.test _ _).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def left (code : Bool) (x : Input) : Code Text :=
  if code then invoke x else match x with
    | .text s => .done s
    | .code _ => .blocked "unconverted numeric input"

theorem left_iff {code x h y t} :
    Flow.Runs machine (left code x) h y t ↔ Matched code x y ∧ t = h := by
  have read : Reads h (left code x) (convert code x) := by
    cases code with
    | true => exact invoke_effect x h
    | false => cases x <;> rfl
  rw [← Flow.VM.execution_iff,read.trace,convert_iff]

end JsProof.Test262.StringUnits.UnitFlow
