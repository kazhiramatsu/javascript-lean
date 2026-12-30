import ObjectIntlTestStringHarness
import ObjectIntlDurationStyles

/-!
Project the options object at GetOption's string conversion boundary. Get still sees the original value. This includes null, minus one, an omitted property and the helper's ordinary object whose toString returns its first sample.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationOpts
open Values Objects
set_option exponentiation.threshold 4096


open Intl.Duration (Axis)
open Intl.Options (ascii field)
open Intl.Options.Choice (textValue)
open Intl.TestString (Input ops codec usable)
open Intl.Digits.Access (Entries Walk literal peek walk plain)

def source (k : Axis) : Input → Entries
  | .missing => []
  | x => [(k.name,x.value)]

def image (k : Axis) (x : Input) : Entries :=
  match x.spelling with
  | none => []
  | some t => [(k.name,textValue t)]

def bag (k : Axis) (x : Input) := literal (source k x)
def view (k : Axis) (x : Input) := literal (image k x)
def realm (k : Axis) (x : Input) : Heap Unit :=
  ⟨[{},Intl.Options.Choice.object,{},bag k x],()⟩

variable {k : Axis} {x : Input} {t : Text}

theorem lookup (k : Axis) (x : Input) : peek (bag k x) k.name = x.value := by
  cases x <;> cases k <;> rfl

def Converted (k : Axis) (x : Input) (t : Text) :=
  ∀ id, Strings.Coerced (ops x id) (realm k x) x.value .string codec.asText
    (.normal t,realm k x)

theorem convertedAt (k : Axis) (ok : usable x = true)
    (eq : x.spelling = some t) : Converted k x t := by
  intro id
  have valid : Strings.allowed t = true := by rw [usable,eq] at ok; exact ok
  cases x with
  | missing => cases eq
  | null | minusOne =>
    cases eq
    exact Strings.coerce_iff.mp (by rfl)
  | method s | text s =>
    cases eq
    refine .value (x:=textValue t) (Conversion.Exotic.run_iff.mp (by rfl)) ?_
    change (if Strings.allowed t then some (Completion.normal t) else none) = _
    rw [valid]; rfl

structure Reads (k : Axis) (x : Input) (ks : List String) : Prop where
  raw : ∀ call, Walk call (realm k x) 3 (bag k x) ks
  value : peek (bag k x) k.name = x.value
  normalized : peek (view k x) k.name = (x.spelling.map textValue).getD .undef
  other : ∀ j, field j ≠ field k.name → peek (bag k x) j = peek (view k x) j
  string : ∀ s, x.spelling = some s → Converted k x s

theorem reads (k : Axis) (ok : usable x = true) (ks : List String) : Reads k x ks := by
  refine ⟨fun call => walk call rfl rfl (plain _) _,lookup _ _,?_,?_,fun _ => convertedAt _ ok⟩
  · cases x <;> cases k <;> rfl
  · intro j ne
    have miss (v : Objects.Value) : peek (literal [(k.name,v)]) j = .undef := by
      unfold peek
      change (match (Object.put {prototype:=some 0} (field k.name) (.fresh v)).own (field j) with
        | some (.data a ..) => a | _ => .undef) = _
      rw [Object.own_put_other _ ne];rfl
    cases x with
    | missing => rfl
    | _ => exact (miss _).trans (miss _).symm

end JsProof.Test262.IntlDurationOpts
