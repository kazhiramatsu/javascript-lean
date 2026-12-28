import ObjectRegExpStrictEscape

/-! ECMA-262 (2025) §§22.2.1, 22.2.1.1 and 22.2.3.4.
A rejection requires a positive grammar witness on the complete
ASCII pattern and the exact Unicode flag. Annex B.1.2 fallbacks
for unmatched braces or quantified assertions do not apply here. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpStrict
open Values (Text)
open Test262.RegExpSyntax (Chars)
open Test262.Negative.RegExp (Claim Permitted pattern flagsOK)
open RegExpFault (ascii exact_input plain)
local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩

def quantified (c : Char) := ['*','+','?','{'].contains c

inductive Violation : Chars → Claim → Prop where
  | escape : Escape xs k → Violation xs (.legacy true k)
  | endpoint : pattern true xs = some (.legacy true .rangeEndpoint) →
      Violation xs (.legacy true .rangeEndpoint)
  | unbalanced : ['(',')','[',']','{','}'].contains c = true → Violation [c] .unclosed
  | missing : quantified c = true → Violation (c :: xs) .missingOperand
  | incomplete {xs : Chars} : plain c = true → xs.contains '}' = false →
      Violation (c :: '{' :: xs) (.legacy true .brace)
  | lookahead : ['=','!'].contains mode = true → quantified c = true →
      Violation ('(' :: '?' :: mode :: '.' :: ')' :: c :: xs) (.assertion true false)

def initial : Chars → Option Claim
  | '(' :: '?' :: mode :: '.' :: ')' :: c :: _ =>
    if ['=','!'].contains mode && quantified c then some (.assertion true false) else none
  | c :: xs =>
    if xs.isEmpty && ['(',')','[',']','{','}'].contains c then some .unclosed
    else if quantified c then some .missingOperand
    else match xs with
      | '{' :: tail => if plain c && !tail.contains '}' then some (.legacy true .brace) else none
      | _ => none
  | [] => none

theorem initial_error (seen : initial cs = some c) : Violation cs c := by
  unfold initial at seen
  split at seen
  next =>
    split at seen
    next yes =>
      cases seen
      obtain ⟨mode,mark⟩ := Bool.and_eq_true_iff.mp yes
      exact .lookahead mode mark
    next => cases seen
  next =>
    split at seen
    next yes =>
      cases seen
      obtain ⟨empty,single⟩ := Bool.and_eq_true_iff.mp yes
      cases List.isEmpty_iff.mp empty
      exact .unbalanced single
    next =>
      split at seen
      next yes => cases seen;exact .missing yes
      next =>
        split at seen
        next =>
          split at seen
          next yes =>
            cases seen
            obtain ⟨unit,none⟩ := Bool.and_eq_true_iff.mp yes
            rw [Bool.not_eq_true'] at none
            exact .incomplete unit none
          next => cases seen
        next => cases seen
  next => cases seen

def classify (xs : Chars) : Option Claim :=
  match escape xs with
  | some kind => some (.legacy true kind)
  | none =>
    match pattern true xs with
    | some (.legacy true .rangeEndpoint) => some (.legacy true .rangeEndpoint)
    | _ => initial xs

theorem classified (seen : classify cs = some c) : Violation cs c := by
  unfold classify at seen
  split at seen
  next k found => cases seen;exact .escape (escaped found)
  next =>
    split at seen
    next eq => cases seen;exact .endpoint eq
    next => exact initial_error seen

theorem Violation.impossible (bad : Violation cs c) (strict : Bool) :
    ¬ Permitted strict c := by
  intro yes
  cases bad <;> cases yes

def invalid (s f : Text) :=
  if f = [117] then
    match ascii s with
    | some cs => (classify cs).isSome
    | none => false
  else false

def Rejected (s f : Text) :=
  f = [117] ∧ flagsOK ['u'] = true ∧
  ∃ xs c, xs.map Char.toNat = s ∧ xs.all (fun ch => ch.toNat < 128) = true ∧
    Violation xs c ∧ ∀ strict, ¬ Permitted strict c

theorem rejected (ok : invalid s f = true) : Rejected s f := by
  rw [invalid] at ok
  split at ok
  next flag =>
    split at ok
    next cs hit =>
      cases bad : classify cs with
      | none => rw [bad] at ok;cases ok
      | some c =>
        have why := classified bad
        exact ⟨flag,rfl,cs,c,(exact_input hit).1,(exact_input hit).2,why,why.impossible⟩
    next => cases ok
  next => cases ok

end JsProof.Objects.RegExpStrict
