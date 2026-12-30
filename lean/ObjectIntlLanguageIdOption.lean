import ObjectIntlLanguageIdAlias
import ObjectIntlLocaleValue
import ObjectIntlPreferenceOperand

/-!
Option conversion with real string-hint dispatch for a user toString.
The only custom return is a primitive String. Absent (undefined) never
calls ToString. Every preceding option Get is an inherited miss.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LanguageId
open Values (Text)
open Options (ReadTo literal_data)
open LocaleOptions (home reached bag schedule silent)
open Preference (str)
abbrev Codec := Strings.Codec

inductive Input where
  | missing | nil | code
  | text (s : Text) | hook (s : Text)
  deriving Repr, Lean.ToExpr, DecidableEq

def Input.value : Input → Value
  | .missing => .undef
  | .nil => .primitive .null
  | .code => .primitive (.number (.ofNat 554))
  | .text s => str s
  | .hook _ => .object 2

def Input.method : Input → Value
  | .hook s => str s
  | x => x.value

def Input.ops (x : Input) (c : Codec) : Strings.Ops Unit :=
  let conv := {Preference.Word.no.conversion with
    call := fun h method self args =>
      if method = .object 1 ∧ self = .object 2 ∧ args = []
        then some (.normal x.method,h) else none }
  ⟨c,conv,11,fun _ _ => none⟩

def Input.message (c : Codec) (x : Input) := c.asText x.method

def Input.decode (c : Codec) (x : Input) : Option (Option Text) := do
  if x = .missing then return none
  let .normal t ← x.message c | none
  return some t

theorem Input.dispatched (x : Input) (c : Codec) :
    Conversion.Exotic.Converts (x.ops c).conversion 11 Preference.base (some .string) x.value
      (.normal x.method,Preference.base) := by
  cases x with
  | hook s => exact Conversion.Exotic.fromObject_iff.mp rfl
  | _ => rfl

theorem Input.coerced {c x t} (ok : Input.message c x = some (.normal t)) :
    Strings.Coerced (x.ops c) Preference.base x.value .string c.asText
      (.normal t,Preference.base) :=
  .value (x.dispatched c) ok

inductive Converted (c : Codec) (x : Input) : Option Text → Prop where
  | fallback : x.value = .undef → Converted c x none
  | yielded : x.value ≠ .undef →
      Strings.Coerced (x.ops c) Preference.base x.value .string c.asText
        (.normal t,Preference.base) → Converted c x (some t)

theorem Input.decoded {x : Input} {c : Codec} {t} (ok : x.decode c = some t) : Converted c x t := by
  rw [decode] at ok
  split at ok
  next eq => subst x; cases ok; exact .fallback rfl
  next ne =>
    cases eq : x.message c with
    | none => rw [eq] at ok; cases ok
    | some a =>
      rw [eq] at ok
      cases a with
      | normal s =>
        cases ok
        refine .yielded ?_ (Input.coerced eq)
        cases x <;> first | contradiction | intro impossible;cases impossible
      | _ => cases ok

structure Obtained (c : Codec) (k : Key) (arg : Input) (value : Option Text) : Prop where
  order : ReadTo .locale silent (home (bag k.kind arg.value)) 5 k.kind.key arg.value schedule
  fields : Preference.Retrieved k.name arg.value
  converted : Converted c arg value

theorem obtained {c k x t} (ok : Input.decode c x = some t) : Obtained c k x t :=
  ⟨(literal_data k.kind.target x.value).read rfl rfl (reached k.kind) silent,
    Preference.retrieved _ _,Input.decoded ok⟩

end JsProof.Objects.Intl.LanguageId
