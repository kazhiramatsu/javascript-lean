import ObjectIntlDateClip
import ObjectDateHint
import ObjectDateRead

/-!
Ordinary Date arguments in a fresh realm. The number hint reaches
Date.prototype[@@toPrimitive], then valueOf and its [[DateValue]]
slot check. DateTimeFormat applies TimeClip to that result.
Clock construction uses Date's UTC-host numeric calendar semantics.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DatePrimitive
open Values (Number)
open Dates (Parts Epoch Input Construct World)
open Conversion (Operations valueOfKey)
open Conversion.Exotic (argument)
set_option exponentiation.threshold 4096

def prototype : Object :=
  { properties := [(.symbol 0,.data (.object 2) false false true),
    (valueOfKey,.data (.object 3) true false true)] }

def heap : Heap Unit :=
  ⟨[{prototype:=some 1},prototype,{},{},{}],()⟩

def world (h : Heap Unit) (ms : Int) : World Unit :=
  ⟨h,fun id => if id = 0 then some (.finite ms) else none⟩

def inner (ms : Int) : Operations Unit where
  get h i k := get (fun _ _ _ h => (.typeError,h)) h i k (.object i) 2
  callable _ fn := decide (fn = .object 2 ∨ fn = .object 3)
  call h fn self args := do
    guard (fn = .object 3 ∧ args = [])
    let (answer,t) ← Dates.enter (world h ms) self args fun _ e _ w =>
      some (.normal (DateClip.value (match e with
        | .invalid => .nan | .finite n => .ofInt n)),w)
    return (answer,t.heap)

def outer (ms : Int) : Operations Unit :=
  {inner ms with call := fun h fn self args => do
    guard (fn = .object 2)
    let [hint] := args | none
    Dates.ToPrimitive.run (inner ms) h self hint }

def ops (ms : Int) (codec : Strings.Codec) : Strings.Ops Unit :=
  ⟨codec,outer ms,0,fun _ _ => none⟩

theorem datePreferred (ms : Int) :
    Dates.ToPrimitive.Steps (inner ms) heap (argument (some .number)) (.object 0)
      (.normal (DateClip.value (.ofInt ms)),heap) :=
  Dates.ToPrimitive.run_iff.mp rfl

theorem converted (ms : Int) (codec : Strings.Codec) :
    Endpoints.Converted .date (ops ms codec) heap (.object 0)
      (.normal (.instant (.ofInt ms)),heap) :=
  Strings.coerce_iff.mp rfl

theorem single {slots : Slots} {owner : ObjectId}
    (valid : slots owner Service.dateTime.name = true) {ms : Int}
    (ok : (Epoch.finite ms).Valid) (codec : Strings.Codec) (proto : ObjectId) :
    DateClip.single slots owner (ops ms codec) proto heap (.object 0) =
      some (.normal (ms,none),heap) := by
  rw [DateClip.single,DateInput.ready valid,DateInput.conversion (by decide) (converted ms codec)]
  change DateInput.finish proto (fun m t =>
    some (DateClip.result proto t (DateClip.clipped (DateClip.atMeasure m) none)))
      (.instant (.ofInt ms)) heap = _
  rw [DateInput.finish,Endpoints.Measure.bad,Dates.TimeClip.exact ok]
  change some (DateClip.result proto heap
    (DateClip.clipped (Dates.TimeClip.run (.ofInt ms)) none)) = _
  rw [Dates.TimeClip.exact ok]
  rfl

def millis (p : Parts) := p.makeDay * Dates.dayMs + p.makeTime

def supported (p : Parts) :=
  decide ((Input.fields p).eval = some (.finite (millis p)))

structure Built (p : Parts) : Prop where
  created : Construct (.fields p) (.finite (millis p))
  valid : (Epoch.finite (millis p)).Valid
  hint : Dates.ToPrimitive.Steps (inner (millis p)) heap (argument (some .number)) (.object 0)
    (.normal (DateClip.value (.ofInt (millis p))),heap)
  formatted : ∀ {slots : Slots} {owner}, slots owner Service.dateTime.name = true →
    ∀ codec proto, DateClip.single slots owner (ops (millis p) codec) proto heap (.object 0) =
      some (.normal (millis p,none),heap)

theorem built {p} (ok : supported p = true) : Built p := by
  have input := Dates.construct (x:=.fields p) (e:=.finite (millis p)) (of_decide_eq_true ok)
  exact ⟨input.1,input.2,datePreferred _,fun hit => single hit input.2⟩

end JsProof.Objects.Intl.DatePrimitive
