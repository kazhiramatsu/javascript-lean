import ObjectIntlClockDigitsClock
import ObjectIntlBindFields

/-!
Check each parsed needle in source order, even if another locale with the
same pattern has passed already. Every locale supplies four distinct
formatters with the same Date instant. The message expressions use only
the locale string already bound by the row iterator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ClockDigits
open Values (Text)
open Iteration.Indexed
open DatePrimitive (millis)
open ArrayJoin.Dense (array)

structure Row where
  lang : Text
  basic : Text
  triple : Text
  pair : Text
  solo : Text
  deriving Repr, Lean.ToExpr

def Row.needle (r : Row) : Form → Text
  | .plain => r.basic
  | .fractional => r.triple
  | .two => r.pair
  | .seconds => r.solo

def text (s : Text) := Value.primitive (.text s)
def Row.items (r : Row) := [r.lang,r.basic,r.triple,r.pair,r.solo].map text

def Row.valid (r : Row) (k : Kind) (ms : Int) :=
  decide (r.lang = k.locale) && forms.all fun f =>
    !(r.needle f).isEmpty && contains (time k f ms) (r.needle f)

structure Executed (r : Row) (k : Kind) (ms : Int) : Prop where
  bindings : ∀ {h : Heap Unit} {i}, BindPair.Chain h → h.node i = some (array id r.items) →
    BindFields.Destructured h i r.items
  locale : ∀ d, Available d →
    Numeral.resolve d ⟨base,k.extension,none⟩ = ⟨r.lang,k.key⟩
  entry : (⟨k.key,k.alphabet⟩ : SystemDigits.Entry) ∈ SystemDigits.table
  alphabet : k.alphabet.check = true
  probes : ∀ f ∈ forms, DateAccess.Visited (settings f) ∧
    (r.needle f).isEmpty = false ∧ Found (time k f ms) (r.needle f)

theorem checked {r : Row} {k ms} (ok : r.valid k ms = true) : Executed r k ms := by
  rw [Row.valid,Bool.and_eq_true,decide_eq_true_eq,Values.checked_all] at ok
  refine ⟨fun ch h => BindFields.bind ch h (by change 5 ≤ Arrays.maxLength; decide),
    fun d avail => ?_,listed _,wellFormed _,?_⟩
  · rw [ok.1,resolved avail]
  intro f mem
  have hit := ok.2 f mem
  rw [Bool.and_eq_true,Bool.not_eq_true'] at hit
  exact ⟨DateAccess.visited _,hit.1,found hit.2⟩

def check (ms : Int) : List Kind → List Row → Bool
  | [],[] => true
  | k::ks,r::rs => r.valid k ms && check ms ks rs
  | _,_ => false

inductive Loop (ms : Int) : List Kind → List Row → Prop where
  | done : Loop ms [] []
  | next : Executed r k ms → Loop ms ks rs → Loop ms (k::ks) (r::rs)

theorem loop {ms ks rs} (ok : check ms ks rs = true) : Loop ms ks rs := by
  induction ks generalizing rs with
  | nil => cases rs with
    | nil => exact .done
    | cons => cases ok
  | cons k ks ih =>
    cases rs with
    | nil => cases ok
    | cons r rs =>
      rw [check,Bool.and_eq_true] at ok
      exact .next (checked ok.1) (ih ok.2)

structure Program where
  date : Dates.Parts
  rows : List Row
  deriving Repr, Lean.ToExpr

def verify (p : Program) :=
  DatePrimitive.supported p.date && check (millis p.date) kinds p.rows

structure Passed (p : Program) : Prop where
  input : DatePrimitive.Built p.date
  fields : Bounded (millis p.date)
  cache : ∀ proto fn h, DateAccess.Received proto fn h
  run : Loop (millis p.date) kinds p.rows

theorem passed {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true] at ok
  exact ⟨DatePrimitive.built ok.1,bounded _,DateAccess.received,loop ok.2⟩

end JsProof.Objects.Intl.ClockDigits
