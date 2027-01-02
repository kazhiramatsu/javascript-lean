import FlowClassStringLockedProbe
import FlowClassStringMutationFile
import Test262StringSurfaceHelper

/-! Choose the replacement value before trying the write. A closure
    allocates a fresh callable. A length probe uses the unboxed string's
    code-unit count and an exactly representable adjacent integer. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringSurface.SurfaceFlow
open Objects
open Flow.Linear (effect sequence machine expectTrue Confirms fetch insist)
open Flow.Linear.Gate (receiving allowed)
open Flow.Linear.Commands (receipt)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V fire fires)
open StringLocked.LockedFlow (data data_iff probe probe_iff delete_modes)
open StringLocked (Locked)
open StringMutation.MutationFlow (resolve resolve_effect requireObject object_iff inherited
  inherited_effect assign assign_iff)
open StringRaw.RawFlow (store store_iff)
open RegExpMatch.AccessFlow (load)
open Values (Text)

def method (s : Text) : Code V :=
  (StringScripts.StringFlow.member (.method ⟨none,.give (.atom (.datum (.text s)))⟩)).bind fun
  | .data v .. => .done v
  | _ => .blocked "expected own method"

theorem method_effect (s h) : effect (method s) h = closure s h := rfl

def replacement (i : ObjectId) (k : Key) (old : V) : Trial → Code V
  | .datum d => .done (.primitive d)
  | .closure s => method s
  | .length =>
    .read fun h => fetch (StringScripts.unbox h 14 i) fun
    | .primitive (.text units) =>
      insist (decide (k = Assign.lengthKey ∧ units.length ≤ 2^53 ∧ old = num units.length))
        (.done (num (moveLength units.length)))
    | _ => .blocked "missing String payload"

theorem replacement_effect (i k old x h) :
    effect (replacement i k old x) h = trial h i k old x := by
  cases x with
  | datum | closure => rfl
  | length =>
    rw [replacement,effect,trial]
    rcases StringScripts.unbox h 14 i with _|(d|_|_) <;> try rfl
    cases d <;> try rfl
    rename_i units
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    by_cases ok : k = Assign.lengthKey ∧ units.length ≤ 2^53 ∧ old = num units.length
    · rw [decide_eq_true ok]
      simp only [guard,ok]
      rfl
    rw [decide_eq_false ok]
    simp only [guard,ok,ite_false]
    rfl

def tryPlan (i : ObjectId) (k : Key) (old : V) (x : Trial) : Code Unit :=
  (replacement i k old x).bind (probe fire i k old)

theorem tried_iff {h i k old x t} :
    Flow.Runs machine (tryPlan i k old x) h () t ↔ Tried h i k old x t := by
  rw [tryPlan,Flow.Linear.joined]
  constructor
  · rintro ⟨v,u,made,seen⟩
    obtain ⟨ok,rfl⟩ := (probe_iff fires).mp seen
    exact ⟨v,(replacement_effect ..).symm.trans made,ok⟩
  rintro ⟨v,made,ok⟩
  exact ⟨v,t,(replacement_effect ..).trans made,(probe_iff fires).mpr ⟨ok,rfl⟩⟩

end JsProof.Test262.StringSurface.SurfaceFlow
