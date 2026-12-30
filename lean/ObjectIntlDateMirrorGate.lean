import ObjectIntlDateMirrorOffset
import ObjectIntlNumericAbruptReject

/-!
Rejecting DateTimeFormat option paths finish before formatter defaults. A named zone lookup is independent of the numeric-offset recognizer. A successful named lookup entails identifier syntax.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateMirror
open Values (Text)
open Locales (text)
open Options (ascii)
open Temporal.ISO (zoneName zoneOffset)
open Digits.Access (Walk Entries literal peek)
abbrev Store := Heap Unit

structure Registry where
  has : Text → Prop
  names : ∀ s, has s → zoneName s = true

inductive Zone (registry : Registry) (s : Text) : Prop where
  | offset : Numeric s n → Zone registry s
  | named : registry.has s → Zone registry s

theorem absent {registry : Registry} {s : Text} (no : ¬registry.has s)
    (bad : zoneOffset s = none) : ¬Zone registry s := by
  intro accepted
  cases accepted with
  | named yes => exact no yes
  | offset ok =>
    have hit := offset_iff.mpr ok
    rw [bad] at hit
    cases hit

def throughZone := Options.resolve .dateTime ++ ["timeZone"]
def throughHour := throughZone ++ ["weekday","era","year","month","day","dayPeriod","hour"]
def bag (k : String) (s : Text) := literal [(k,text s)]
def state (k : String) (s : Text) : Store := ⟨[{},bag k s],()⟩

structure Selected (k : String) (s : Text) (keys : List String) : Prop where
  earlier : ∃ tail, keys ++ tail = Options.names .dateTime
  reads : ∀ call, Walk call (state k s) 1 (bag k s) keys
  supplied : peek (bag k s) k = text s
  string : Strings.Coerced Options.Range.ops (state k s) (text s) .string
    Options.Range.codec.asText (.normal s,state k s)

theorem selected {s} (ok : Strings.allowed s = true) k keys
    (starts : ∃ later, keys ++ later = Options.names .dateTime) : Selected k s keys := by
  refine ⟨starts,fun _ => Digits.Access.walk _ rfl rfl (Digits.Access.plain _) _,?_,?_⟩
  · have own : (bag k s).own (Options.field k) = some (.fresh (text s)) :=
      Object.own_put ..
    rw [peek,own];rfl
  · apply Options.Range.direct
    change (if Strings.allowed s then some (Completion.normal s) else none) = _
    rw [ok];rfl

def range (s : Text) (proto : ObjectId) :=
  LocaleEntry.range proto (state "timeZone" s)

structure Refused (r : Registry) (s : Text) : Prop where
  access : Selected "timeZone" s throughZone
  impossible : ¬Zone r s
  thrown : ∀ proto,
    (range s proto).1 = .throwValue (.object 2) ∧
    (state "timeZone" s).node 2 = none ∧
    (range s proto).2.node 2 = some {prototype:=some proto}

theorem refused {s} {r : Registry} (ok : Strings.allowed s = true)
    (bad : zoneOffset s = none) (missing : ¬ r.has s) : Refused r s :=
  ⟨selected ok _ _ ⟨Options.components ++ ["formatMatcher","dateStyle","timeStyle"],rfl⟩,
    absent missing bad,fun _ => ⟨rfl,rfl,rfl⟩⟩

def malformed (s : Text) := Strings.allowed s && !zoneName s && decide (zoneOffset s = none)

theorem universal {s} (ok : malformed s = true) (r : Registry) : Refused r s := by
  rw [malformed,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  exact refused ok.1.1 ok.2 (fun yes => Bool.false_ne_true (ok.1.2.symm.trans (r.names _ yes)))

end JsProof.Objects.Intl.DateMirror
