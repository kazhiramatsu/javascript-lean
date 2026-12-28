import Test262TemporalZone
import Test262TemporalWrongRead

/-!
For a provided argument the time zone conversion has no ToString
fallback. An ordinary object has no [[TimeZone]] slot. Duration has
other internal slots but cannot supply a time zone either. Leave
undefined and ZonedDateTime outside this fragment of abrupt calls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneWrong
open Objects Objects.Temporal
open Values (Text Datum)
open GeneratorMeta (V ascii)
open TemporalCalendar (Row Cell Make Sample Wrong)
open TemporalZone (Realm Aux)
open TemporalTypes (TypeErrorInfo Fault errors)

variable {S : Type} {w t : World S} {e : Aux} {d : Bool} {a : Sample} {v : V}

/-- Only the definite early errors. None also includes inputs outside our grammar. -/
def failure (w : World S) : V → Option Fault
  | .primitive .undef => none
  | .primitive (.text x) =>
    match ZoneString.parse x with
    | some (.invalid _) => some .range
    | _ => none
  | .object i =>
    match w.internal i with
    | none => some .type
    | some payload => if payload.family = .zonedDateTime then none else some .type
  | _ => some .type

theorem type_failure (bad : Wrong w v) :
    failure w v = some .type ∧ ∀ d, TemporalWrong.expected d v = .type := by
  cases bad with
  | primitive h =>
    rename_i x
    cases x <;> first | exact ⟨rfl,fun _ => rfl⟩ | cases h
  | symbol => exact ⟨rfl,fun _ => rfl⟩
  | missing _ absent => exact ⟨by rw [failure,absent],fun _ => rfl⟩
  | duration _ slot kind => exact ⟨by rw [failure,slot];dsimp only;rw [kind];rfl,fun _ => rfl⟩

def accepts (d : Bool) : Sample → Bool
  | .scalar (.text s) => d && match ZoneString.parse s with
    | some (.invalid _) => true
    | _ => false
  | .scalar x => TemporalCalendar.kind x
  | _ => true

inductive Bad (w : World S) (d : Bool) : V → Prop where
  | wrong {x} : Wrong w x → Bad w d x
  | invalid {s why} : d = true → ZoneString.parse s = some (.invalid why) →
      Bad w d (.primitive (.text s))

theorem Bad.later (bad : Bad w d v) (ext : w.extendsHeap t) : Bad t d v := by
  cases bad with
  | wrong h => exact .wrong (h.preserved ext)
  | invalid h parse => exact .invalid h parse

theorem Bad.error (bad : Bad w d v) :
    failure w v = some (TemporalWrong.expected d v) := by
  cases bad with
  | wrong h => rw [(type_failure h).2 d]; exact (type_failure h).1
  | invalid h parse => rw [failure,parse,TemporalWrong.expected,h];rfl

theorem rejected (m : Make e w a v t) (ok : accepts d a = true) : Bad t d v := by
  cases m with
  | scalar =>
    rename_i x
    cases x with
    | text s =>
      rw [accepts,Bool.and_eq_true] at ok
      cases h : ZoneString.parse s with
      | none => rw [h] at ok; cases ok.2
      | some verdict =>
        cases verdict with
        | valid => rw [h] at ok; cases ok.2
        | invalid => exact .invalid ok.1 h
    | undef => cases ok
    | null | number | flag | big => exact .wrong (.primitive rfl)
  | symbol => exact .wrong .symbol
  | empty =>
    obtain ⟨_,node,slot,_⟩ := World.push_state w {prototype := some e.objectProto} none
    exact .wrong (.missing node slot)
  | duration made =>
    obtain ⟨_,_,valid,_,_,_,node,slot,_⟩ := made
    exact .wrong (.duration node slot valid.2.2.1)

end JsProof.Test262.TemporalZoneWrong
