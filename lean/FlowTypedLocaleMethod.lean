import Test262TypedLocale
import FlowTypedJoinHooks
import FlowLocaleSchedule

/-! A locale method can throw on invocation, on text conversion, or on
the valueOf fallback. Record both the receiver and the site before
returning a tag or allocating the observed error. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleComposition
open TypedLocale
open TypedSpecies (Input)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Factory Features)
open Flow.Linear (Code machine effect)
open DataViewFlow (Trace)
open GeneratorMeta (V str)
open Values (Text)
variable {p : TypedLocale.Program} {a : Input} {e : Element} {f : Factory} {le : Bool}
  {mem : Bytes} {s : Snapshot} {h t : Memory} {x : Hook}
open Flow.OrdinaryAccess (Dispatcher Dispatches)
open Assignments (ascii)
abbrev Reply := Code Memory (Objects.Completion V)

def error : Reply := .read fun h =>
  let (i,u) := h.allocate errorObject
  .write {u with extra:={h.extra with error:=some i}} (.done (.throwValue (.object i)))

def invalid : Reply := .read fun h =>
  .write {h with extra:={h.extra with unexpected:=true}} (.done .typeError)

def atStep (x : Hook) (site : Site) : Reply := .read fun h =>
  let n := h.extra.calls + 1
  .write {h with extra:={h.extra with calls:=n,atSite:=h.extra.atSite ++ [site]}}
    (match x.action with
    | .fail later => if later ∧ n ≤ 1 then .done (.normal .undef) else error
    | .tag =>
      match NumberText.render (.ofNat n) with
      | some tag => .done (.normal (.primitive (.text (ascii "hacks" ++ tag))))
      | none => invalid)

theorem step_eq (x : Hook) (site : Site) (h : Memory) :
    effect (atStep x site) h = some (act x site h) := by
  rw [atStep,effect]
  dsimp only
  rw [effect,act]
  dsimp only
  cases x.action with
  | fail later =>
    dsimp only
    by_cases hit : later ∧ h.extra.calls + 1 ≤ 1
    · rw [ite_eq_left hit,ite_eq_left hit]; rfl
    · rw [ite_eq_right hit,ite_eq_right hit]; rfl
  | tag =>
    cases NumberText.render (.ofNat (h.extra.calls + 1)) <;> rfl

def receive (x : Hook) (v : V) : Reply := .read fun h =>
  .write {h with extra:={h.extra with seen:=h.extra.seen ++ [v]}}
    (if x.site = .direct then atStep x .direct else .read fun t =>
      let (i,u) := t.allocate (returned x)
      .write u (.done (.normal (.object i))))

theorem receive_eq (x : Hook) (v : V) (h : Memory) :
    effect (receive x v) h = some (invoke x h v) := by
  rw [receive,effect,effect,invoke]
  dsimp only
  by_cases yes : x.site = .direct
  · rw [ite_eq_left yes,ite_eq_left yes,step_eq]
  · rw [ite_eq_right yes,ite_eq_right yes]; rfl

def fire (x : Hook) : Dispatcher Effect Empty Empty := fun i self args =>
  if i = idMethod then receive x self
  else if args ≠ [] then invalid
  else if i = idString then atStep x .text
  else if i = idFallback then atStep x .fallback
  else if i = idUnused then error
  else if i = 1 then .done (.normal self)
  else if i = 2 then .done (.normal (str "[object Object]"))
  else invalid

theorem dispatches (x : Hook) : Dispatches machine (fire x) (call x) := by
  intro i self args h out t
  rw [Flow.Linear.runs_iff]
  have same : effect (fire x i self args) h = some (call x i self args h) := by
    unfold fire call
    by_cases method : i = idMethod
    · rw [ite_eq_left method,ite_eq_left method,receive_eq]
    · rw [ite_eq_right method,ite_eq_right method]
      by_cases empty : args ≠ []
      · rw [ite_eq_left empty,ite_eq_left empty]; rfl
      · rw [ite_eq_right empty,ite_eq_right empty]
        by_cases text : i = idString
        · rw [ite_eq_left text,ite_eq_left text,step_eq]
        · rw [ite_eq_right text,ite_eq_right text]
          by_cases alt : i = idFallback
          · rw [ite_eq_left alt,ite_eq_left alt,step_eq]
          · rw [ite_eq_right alt,ite_eq_right alt]
            rcases i with _|_|_|_|_|_|_|_ <;> rfl
  rw [same]

end JsProof.Test262.TypedLocaleComposition
