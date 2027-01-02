import FlowClassStringCastInitialize
import Test262StringCastHistory

/-! Registered conversions run their counter increment first. An abrupt completion therefore carries the new counter value, even when constructing a fresh error object. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCast.CastFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode tick tick_effect fire fires get raise)

def outcome : Exit → OutcomeCode V
  | .value v => .done (.normal (.primitive v))
  | .symbol => .read fun h =>
    .write {h with extra.issued := h.extra.issued+1} (.done (.normal (.symbol (13+h.extra.issued))))
  | .message s => .done (.throwValue (.primitive (.text s)))
  | .error => raise

theorem outcome_effect (e h) : effect (outcome e) h = some (finish h e) := by
  cases e <;> rfl

def invoke (m : Method) : OutcomeCode V :=
  (tick m.counter).bind fun _ => outcome m.exit

theorem invoke_effect (m h) : effect (invoke m) h = applyMethod m h := by
  rw [invoke,applyMethod]
  apply Flow.Linear.Gate.changed (tick_effect m.counter h)
  intro t
  exact outcome_effect m.exit t

def dispatch (fs : Registry) (v self : V) : OutcomeCode V :=
  match v with
  | .object id =>
    match method fs id with
    | some m => invoke m
    | none =>
      if id = 2 then .done (.normal self)
      else if id = 3 then .done (.normal (.primitive (.text (Assignments.ascii "[object Object]"))))
      else .blocked "non-callable conversion"
  | _ => .blocked "non-object conversion method"

theorem dispatch_effect (fs v self args h) :
    effect (dispatch fs v self) h = call fs h v self args := by
  cases v with
  | object i =>
    dsimp only [dispatch,call]
    cases method fs i with
    | some m => exact invoke_effect m h
    | none =>
      dsimp only
      by_cases a : i = 2
      · rw [ite_eq_left a,ite_eq_left a]; rfl
      rw [ite_eq_right a,ite_eq_right a]
      by_cases b : i = 3
      · rw [ite_eq_left b,ite_eq_left b]; rfl
      rw [ite_eq_right b,ite_eq_right b]
      rfl
  | _ => rfl

def conversion (fs : Registry) : Flow.Coercion.Methods State Empty Empty :=
  ⟨get,callable fs,fun f recv _ => dispatch fs f recv⟩

theorem models (fs) :
    Flow.Coercion.Models machine (conversion fs) (ops fs).strings.conversion := by
  refine ⟨fun i k => Flow.OrdinaryAccess.get_iff fires i k _ 3,fun _ _ => rfl,?_⟩
  intro f self args h out t
  rw [Flow.Linear.runs_iff,conversion]
  exact (dispatch_effect fs f self args h) ▸ Iff.rfl

end JsProof.Test262.StringCast.CastFlow
