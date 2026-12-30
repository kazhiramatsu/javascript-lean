import ObjectRegExpBuffer
import ObjectRegExpStrictGrammar
import ObjectRegExpQuantifierError

/-! Buffer assertions are admitted only with Unicode mode. They can be
Terms but never quantified Atoms. The annex fallback for quantifying
a lookahead does not cover a Unicode assertion. The baseline grammar
also rejects the single escaped letter, for a different reason. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpBuffer
open Values (Text)
open RegExpCore (Cursor Matcher Forward)
open RegExpFault (ascii exact_input marker lazyTail violates)
open Test262.Negative.RegExp (flagsOK Permitted)

def symbol : Nat → Option Anchor
  | 65 => some .start
  | 122 => some .stop
  | 90 => some .terminal
  | _ => none

def lone : Text → Option Anchor
  | [92,c] => symbol c
  | _ => none

theorem symbol_iff {a} : symbol c = some a ↔ c = a.letter.toNat := by
  constructor
  · unfold symbol
    split <;> intro eq <;> cases eq <;> rfl
  · intro eq;rw [eq];cases a <;> rfl

theorem lone_iff {a} : lone xs = some a ↔ xs = a.units := by
  constructor
  · unfold lone
    split
    next c =>
      intro hit
      rw [symbol_iff.mp hit]
      rfl
    next => intro h;cases h
  · intro same;rw [same];cases a <;> rfl

def unicode (flags : Text) :=
  match ascii flags with
  | none => false
  | some cs => flagsOK cs && (flags.contains 117 || flags.contains 118)

def Unicode (flags : Text) :=
  ∃ cs, cs.map Char.toNat = flags ∧ cs.all (fun c => c.toNat < 128) = true ∧
    flagsOK cs = true ∧ (flags.contains 117 = true ∨ flags.contains 118 = true)

theorem unicode_sound {f} (ok : unicode f = true) : Unicode f := by
  unfold unicode at ok
  split at ok
  next => cases ok
  next cs hit =>
    obtain ⟨good,mode⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨cs,(exact_input hit).1,(exact_input hit).2,good,?_⟩
    cases h : f.contains 117 with
    | true => exact .inl rfl
    | false => rw [h,Bool.false_or] at mode;exact .inr mode

def Compiled (s f : Text) (a : Anchor) :=
  Unicode f ∧ s = a.units ∧ Forward a.matcher ∧
    ∀ x k y, a.matcher x k = some y ↔ Accepted a x.index x.rest ∧ k x = some y

theorem compiled {s f a} (ok : unicode f = true) (hit : lone s = some a) :
    Compiled s f a :=
  ⟨unicode_sound ok,lone_iff.mp hit,a.forward,fun _ _ _ => zero_width⟩

theorem baseline (a : Anchor) :
    RegExpStrict.Violation ['\\',a.letter] (.legacy true .identityEscape) :=
  .escape (.atom (.single (by cases a <;> rfl)))

theorem no_identity (a : Anchor) (strict : Bool) :
    ¬Permitted strict (.legacy true .identityEscape) :=
  (baseline a).impossible strict

def quantifier (q : Text) :=
  match ascii q with
  | none => false
  | some cs =>
    match marker cs with
    | none => false
    | some (bounds,tail) => !violates bounds && (lazyTail tail).isEmpty

def Quantifier (q : Text) :=
  ∃ cs bounds tail, cs.map Char.toNat = q ∧
    cs.all (fun c => c.toNat < 128) = true ∧
    marker cs = some (bounds,tail) ∧ violates bounds = false ∧ lazyTail tail = [] ∧
    RegExpFault.QuantifierError cs .missingOperand

theorem quantified {q} (ok : quantifier q = true) : Quantifier q := by
  unfold quantifier at ok
  split at ok
  next => cases ok
  next cs raw =>
    split at ok
    next => cases ok
    next b tail hit =>
      obtain ⟨yes,rest⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨cs,b,tail,(exact_input raw).1,(exact_input raw).2,hit,
        (by cases e : violates b with
        | false => rfl
        | true => rw [e] at yes; cases yes),List.isEmpty_iff.mp rest,.missing hit⟩

def Orphaned (pattern flags : Text) :=
  ∃ a q, Compiled a.units flags a ∧ Quantifier q ∧ pattern = a.units ++ q ∧
    ∀ strict, ¬Permitted strict .missingOperand

theorem orphaned {s f a q} (mode : unicode f = true) (key : lone s = some a)
    (suffix : quantifier q = true) : Orphaned (s ++ q) f := by
  have error := quantified suffix
  obtain ⟨cs,b,t,_,_,_,_,_,bad⟩ := quantified suffix
  have same := lone_iff.mp key
  cases same
  exact ⟨a,q,compiled mode key,error,rfl,bad.impossible⟩

end JsProof.Objects.RegExpBuffer
