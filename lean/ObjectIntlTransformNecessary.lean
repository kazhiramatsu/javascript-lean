import ObjectIntlTagAliasInvoke

/-!
Check two readings of the transformation field. RFC 6497 §2.2 and the
pinned testIntl.js use a separated key and one or more value subtags.
The displayed UTS #35 production joins the key to the first value and
requires a further subtag. Either demands at least two consumed tokens.
A first-field condition deliberately ignores the remaining fields.
Start at the first extension after language, script, region and variants.
Do not look through another singleton or private-use material.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Transform
open Values (Text)
open TagOrder (Parts)
open LocaleOptions (typePart)

inductive Reading where
  | separated | joined
  deriving Repr, Lean.ToExpr, DecidableEq

def key : Text → Bool
  | [a,b] => Language.letter a && Language.digit b
  | _ => false

def candidate : Reading → Text → Bool
  | .separated,k => key k
  | .joined,a::b::cs => key [a,b] && typePart cs
  | .joined,_ => false

inductive First (d : Reading) : Parts → Prop where
  | field : candidate d k = true → typePart value = true → First d (k::value::rest)

def first (d : Reading) : Parts → Bool
  | k::x::_ => candidate d k && typePart x
  | _ => false

inductive Tail (d : Reading) : Parts → Prop where
  | stop : Tail d []
  | variant : Language.variant v = true → Tail d xs → Tail d (v::xs)
  | fields : First d xs → Tail d xs

def tail (d : Reading) : Parts → Bool
  | [] => true
  | x::xs => first d (x::xs) || (Language.variant x && tail d xs)

inductive Optional (p : Text → Bool) (q : Parts → Prop) : Parts → Prop where
  | absent : q xs → Optional p q xs
  | present : p x = true → q xs → Optional p q (x::xs)

def opt (p : Text → Bool) (q : Parts → Bool) (xs : Parts) :=
  q xs || match xs with | [] => false | x::ys => p x && q ys

inductive Necessary (d : Reading) : Parts → Prop where
  | fields : First d xs → Necessary d xs
  | language : Language.language l = true →
      Optional Language.script (Optional Language.region (Tail d)) xs → Necessary d (l::xs)

def plausible (d : Reading) : Parts → Bool
  | [] => false
  | l::xs => first d (l::xs) || (Language.language l &&
    opt Language.script (opt Language.region (tail d)) xs)

variable {d : Reading} {xs : Parts}

theorem First.checked (ok : First d xs) : first d xs = true := by
  cases ok with
  | field a b => exact (Bool.and_eq_true _ _).mpr ⟨a,b⟩

theorem Tail.checked (ok : Tail d xs) : tail d xs = true := by
  induction ok with
  | stop => rfl
  | variant valid _ ih =>
    rw [tail,Bool.or_eq_true,Bool.and_eq_true]
    exact .inr ⟨valid,ih⟩
  | fields field =>
    have initial := field.checked
    cases field
    rw [tail,initial];rfl

theorem Optional.checked {p q test}
    (check : ∀ {us}, q us → test us = true)
    (ok : Optional p q xs) : opt p test xs = true := by
  unfold opt
  rw [Bool.or_eq_true]
  cases ok with
  | absent more => exact .inl (check more)
  | present test more => exact .inr ((Bool.and_eq_true _ _).mpr ⟨test,check more⟩)

theorem Necessary.checked (ok : Necessary d xs) : plausible d xs = true := by
  cases ok with
  | fields field =>
    have initial := field.checked
    cases field
    rw [plausible,initial];rfl
  | language name body =>
    rw [plausible,Bool.or_eq_true,Bool.and_eq_true]
    exact .inr ⟨name,Optional.checked (Optional.checked Tail.checked) body⟩

def Required (d : Reading) (s : Text) :=
  Language.Necessary s ∧ ∀ xs, (TagOrder.prepare s).2 = [116]::xs →
    Necessary d (TagOrder.span Language.field xs).1

def reject (d : Reading) (s : Text) :=
  Language.rejected s ||
    match (TagOrder.prepare s).2 with
    | [116]::xs => !plausible d (TagOrder.span Language.field xs).1
    | _ => false

theorem rejected {s} (bad : reject d s = true) : ¬ Required d s := by
  rintro ⟨general,extension⟩
  rw [reject,Bool.or_eq_true] at bad
  rcases bad with simple|part
  · exact Language.impossible simple general
  · split at part
    next xs eq => rw [(extension xs eq).checked] at part;cases part
    next => cases part

def invalid (s : Text) :=
  Strings.allowed s && reject .separated s && reject .joined s

structure Invalid (s : Text) : Prop where
  allowed : Strings.allowed s = true
  excluded : ∀ d, ¬ Required d s

theorem violation {s} (bad : invalid s = true) : Invalid s := by
  rw [invalid,Bool.and_eq_true,Bool.and_eq_true] at bad
  exact ⟨bad.1.1,fun d => by cases d;exact rejected bad.1.2;exact rejected bad.2⟩

end JsProof.Objects.Intl.Transform
