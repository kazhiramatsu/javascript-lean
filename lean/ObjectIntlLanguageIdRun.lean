import ObjectIntlLanguageIdOption

/-!
A proven malformed initial tag rejects before all option reads. The
validation of an option can only reject after normalization and conversion.
Unsupported data falls outside the relation and cannot witness an error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LanguageId
open Values (Text)
open LocaleOptions (Refused bag schedule)

inductive Reply where
  | returned (s : Text)
  | badTag
  | badOption
  deriving Repr, DecidableEq, Lean.ToExpr

def valid (k : Key) (v : Option Text) := v.all k.kind.admits

def update (c : Codec) (k : Key) (old : Entry) (x : Input) : Option Reply :=
  (x.decode c).bind fun value =>
    if valid k value then (normalize (put old k value)).map fun e => .returned e.render
    else if LocaleOptions.check c k.kind x.value then some .badOption else none

def run (c : Codec) (k : Key) (raw : Text) (x : Input) : Option Reply :=
  if Locales.malformed raw then some .badTag
  else if Strings.allowed raw then (normalize (parse raw)).bind fun old => update c k old x
  else none

inductive Updated (c : Codec) (k : Key) (old : Entry) (x : Input) : Reply → Prop where
  | success : Obtained c k x v → (∀ s, v = some s → k.kind.Valid s) →
      Normal (put old k v) final → final.tail = old.tail →
      Updated c k old x (.returned final.render)
  | invalid : Obtained c k x (some v) → ¬ k.kind.Valid v →
      Refused c k.kind x.value (bag k.kind x.value) schedule →
      Updated c k old x .badOption

inductive Executed (c : Codec) (k : Key) (raw : Text) (x : Input) : Reply → Prop where
  | tag : Locales.Invalid raw → Executed c k raw x .badTag
  | after : Strings.allowed raw = true →
      (parse raw).language = (Language.parts raw).1 →
      (parse raw).subtags = (Language.parts raw).2 →
      Normal (parse raw) old → Updated c k old x reply →
      Executed c k raw x reply

theorem updated {c k old x r} (ok : update c k old x = some r) : Updated c k old x r := by
  obtain ⟨v,decoded,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next good =>
    cases eq : normalize (put old k v) with
    | none => rw [eq] at rest;cases rest
    | some final =>
      rw [eq] at rest; cases rest
      have phases := normalized eq
      refine .success (obtained decoded) ?_ phases (phases.suffix.trans (tail_unchanged ..))
      intro s given
      subst v
      exact LocaleOptions.Kind.admits_iff.mp good
  next bad =>
    split at rest
    next denied =>
      cases rest
      cases v with
      | none => exact False.elim (bad rfl)
      | some t =>
        exact .invalid (obtained decoded)
          (fun h => bad (LocaleOptions.Kind.admits_iff.mpr h)) (LocaleOptions.literal denied)
    next => cases rest

theorem executed {c k raw x r} (ok : run c k raw x = some r) : Executed c k raw x r := by
  rw [run] at ok
  split at ok
  next invalid => cases ok; exact .tag (Locales.invalid invalid)
  next =>
    split at ok
    next allowed =>
      obtain ⟨old,pre,rest⟩ := Assign.bind_some_iff.mp ok
      exact .after allowed (parsed raw).1 (parsed raw).2 (normalized pre) (updated rest)
    next => cases ok

theorem invalid_first {raw : Text} (bad : Locales.malformed raw = true) (k) (x) (c) :
    run c k raw x = some .badTag := by rw [run,ite_eq_left bad]

theorem order {raw : Text} {k x c} (ok : Executed c k raw x .badOption) :
    ∃ old v, Normal (parse raw) old ∧ Obtained c k x (some v) ∧ ¬ k.kind.Valid v := by
  cases ok with
  | after _ _ _ canonical attempt =>
    cases attempt with
    | invalid got bad _ => exact ⟨_,_,canonical,got,bad⟩

end JsProof.Objects.Intl.LanguageId
