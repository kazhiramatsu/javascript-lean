import Test262RegExpResult
import Test262RegExpClosureValue

/-! A replacement function is distinct from exec. The same conversion
operations also serve methods created dynamically by a callback. A
dynamic method is found in the heap of the completed call, before the
next string conversion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCallback
open Objects
open StringScripts (State World user)
open RegExpReplace (parameters functional)
open Outcome (Then)

abbrev Library := Objects.RegExpMatches.Ops State
abbrev Reply := Outcome State Objects.Value
abbrev Action := World → Objects.Value → List Objects.Value → Option Reply

def dynamic (h : World) : Objects.Value → Bool
  | .object i => (user h i).isSome
  | _ => false

def install (prior : Library) (fn : ObjectId) (act : Action) : Library :=
  let old := prior.exec.strings.conversion
  {prior with
    exec.strings.conversion.callable := fun h v =>
      decide (v = .object fn) || dynamic h v || old.callable h v
    exec.strings.conversion.call := fun h v self args =>
      if v = .object fn then act h self args
      else if dynamic h v then StringScripts.call h v self args
      else old.call h v self args}

variable (prior : Library) (fn : ObjectId) (act : Action)

theorem dispatch (h : World) (self args) :
    (install prior fn act).exec.strings.conversion.callable h (.object fn) = true ∧
    (install prior fn act).exec.strings.conversion.call h (.object fn) self args =
      act h self args := by
  change (decide (Objects.Value.object fn = .object fn) || _ || _) = true ∧
    (if Objects.Value.object fn = .object fn then _ else _) = _
  rw [decide_eq_true rfl,ite_eq_left rfl]
  exact ⟨rfl,rfl⟩

theorem method_call (other : i ≠ fn) (found : user h i = some body) (self args) :
    (install prior fn act).exec.strings.conversion.call h (.object i) (.object self) args =
      StringScripts.invoke body h := by
  have ne : Objects.Value.object i ≠ .object fn := by
    intro eq
    cases eq
    exact other rfl
  change (if Objects.Value.object i = .object fn then _
    else if dynamic h (.object i) then _ else _) = _
  have yes : dynamic h (.object i) = true := by rw [dynamic,found]; rfl
  rw [ite_eq_right ne,ite_eq_left yes]
  simp only [StringScripts.call,found]

theorem applies :
    functional (install prior fn act).exec s m (.object fn) h = some out ↔
      Then (act h .undef (parameters s m))
        (fun value t => Strings.Coerced (install prior fn act).exec.strings t value .string
          (install prior fn act).exec.strings.codec.asText) out := by
  rw [RegExpReplace.functional_iff,RegExpReplace.Applied,(dispatch prior fn act h _ _).2]

theorem throws (failed : act h .undef (parameters s m) = some (.throwValue e,t)) :
    functional (install prior fn act).exec s m (.object fn) h = some (.throwValue e,t) :=
  (applies prior fn act).mpr (.thrown failed)

end JsProof.Test262.RegExpCallback
