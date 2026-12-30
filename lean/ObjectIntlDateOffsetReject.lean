import ObjectIntlDateMirrorGate
import ObjectIntlCanonicalBox
import ObjectIntlNumericAbruptCapture
import Test262Reflexivity

/-!
The two locale argument forms both reach timeZone. No locale-matching result is needed. Invalid numeric offsets and non-ASCII signs fail independently of the contents of the time-zone registry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateOffset
open Values (Text)
open Options (ascii)
open DateMirror (Registry malformed Refused)
open NumericAbrupt (Caught Ready)
set_option maxHeartbeats 1200000

def en := ascii "en"
def locale (explicit : Bool) := if explicit then Locales.text en else Value.undef
def tags (explicit : Bool) := if explicit then [en] else []
def after (explicit : Bool) := if explicit then
    (Filter.before.allocate (ArrayCallback.Dense.buffer (some Canonical.Box.ops.arrayProto) [locale true])).2
  else Filter.before

theorem collected (explicit : Bool) :
    Canonical.collectInput Canonical.Box.ops Filter.before (locale explicit) =
      some (.normal (tags explicit),after explicit) := by
  cases explicit <;> kernel_rfl

def check (explicit : Bool) (s : Text) :=
  malformed s && (explicit || Strings.allowed (s ++ ascii ":"))

structure Rejected (r : Registry) (explicit : Bool) (s : Text) (h : Heap Unit) : Prop where
  localeList : Canonical.collectInput Canonical.Box.ops Filter.before (locale explicit) =
      some (.normal (tags explicit),after explicit)
  optionRead : Refused r s
  diagnostic : explicit = false → Text.Representable (s ++ ascii ":")
  result : Caught h .range

theorem rejected {explicit s} (ok : check explicit s = true) (r : Registry)
    {h} (init : Ready h) : Rejected r explicit s h := by
  rw [check,Bool.and_eq_true] at ok
  refine ⟨collected _,DateMirror.universal ok.1 r,?_,NumericAbrupt.caught init _⟩
  intro no
  rw [no] at ok
  exact Strings.allowed_iff.mp ok.2

inductive Attempts (r : Registry) (explicit : Bool) : List Text → Heap Unit → Prop where
  | done : Ready h → Attempts r explicit [] h
  | next : Rejected r explicit s h →
      Attempts r explicit rest (NumericAbrupt.extend h .range) → Attempts r explicit (s::rest) h

theorem all {explicit xs} (good : List.all xs (check explicit) = true)
    (r : Registry) {h} (init : Ready h) : Attempts r explicit xs h := by
  induction xs generalizing h with
  | nil => exact .done init
  | cons s rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at good
    have yes := rejected good.1 r init
    exact .next yes (ih good.2 yes.result.keep)

end JsProof.Objects.Intl.DateOffset
