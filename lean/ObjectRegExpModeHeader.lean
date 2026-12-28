import ObjectRegExpViolation

/-! ECMA-262 (2025) §22.2.1.1. A modifier header must use the
literal lowercase letters i, m, s without repetition across both
lists. IgnoreCase, canonical equivalence, and a Unicode flag do not
change this grammar. We inspect BMP scalar headers, for which the
code unit and code point interpretations coincide. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpModeHeader
open Values (Text)
open RegExpFault (ascii exact_input)
open Test262.Negative.RegExp (Claim Permitted permitted flagsOK)
open Test262.RegExpSyntax (Chars)

def bmp (t : Text) : Option Chars :=
  let cs := t.map Char.ofNat
  if cs.map Char.toNat = t ∧ cs.all (fun c => c.toNat < 65536) then some cs else none

theorem exact_bmp (ok : bmp t = some cs) :
    cs.map Char.toNat = t ∧ cs.all (fun c => c.toNat < 65536) = true := by
  unfold bmp at ok
  dsimp only at ok
  split at ok
  next valid => cases ok;exact valid
  next => cases ok

def letter (c : Char) := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

def headChar (c : Char) := letter c || ('0' ≤ c && c ≤ '9') || c.toNat == 0 || c.toNat ≥ 128

inductive Shape : Chars → Claim → Prop where
  | add {yes : Chars} : yes.all headChar = true → letter z = true →
      Shape ('(' :: '?' :: yes ++ [':',z,')']) (.modifiers true false yes)
  | both {yes no : Chars} : yes.all headChar = true → no.all headChar = true → letter z = true →
      Shape ('(' :: '?' :: yes ++ '-' :: no ++ [':',z,')']) (.modifiers true true (yes ++ no))

def header : Chars → Option Claim
  | '(' :: '?' :: tail =>
    let yes := tail.takeWhile headChar
    match tail.dropWhile headChar with
    | [':',z,')'] =>
      if yes.all headChar ∧ letter z ∧ tail = yes ++ [':',z,')'] then
        some (.modifiers true false yes)
      else none
    | '-' :: rest =>
      let no := rest.takeWhile headChar
      match rest.dropWhile headChar with
      | [':',z,')'] =>
        if yes.all headChar ∧ no.all headChar ∧ letter z ∧ tail = yes ++ '-' :: no ++ [':',z,')'] then
          some (.modifiers true true (yes ++ no))
        else none
      | _ => none
    | _ => none
  | _ => none

theorem shaped (ok : header cs = some c) : Shape cs c := by
  unfold header at ok
  split at ok
  next tail =>
    dsimp only at ok
    split at ok
    next z =>
      split at ok
      next good =>
        cases ok
        exact (congrArg (fun xs => Shape ('(' :: '?' :: xs) _) good.2.2).mpr
          (.add good.1 good.2.1)
      next => cases ok
    next rest =>
      split at ok
      next z =>
        split at ok
        next good =>
          cases ok
          exact (congrArg (fun xs => Shape ('(' :: '?' :: xs) _) good.2.2.2).mpr
            (.both good.1 good.2.1 good.2.2.1)
        next => cases ok
      next => cases ok
    next => cases ok
  next => cases ok

def violation (s f : Text) : Option Claim := do
  let fs ← ascii f
  if flagsOK fs then
    let c ← header (← bmp s)
    if permitted false c then none else some c
  else none

def invalid (s f : Text) := (violation s f).isSome

def Rejected (s f : Text) :=
  ∃ cs fs c, cs.map Char.toNat = s ∧ cs.all (fun d => d.toNat < 65536) = true ∧
    fs.map Char.toNat = f ∧ flagsOK fs = true ∧ Shape cs c ∧ ∀ strict, ¬ Permitted strict c

theorem rejected (ok : invalid s f = true) : Rejected s f := by
  cases hit : violation s f with
  | none => rw [invalid,hit] at ok;cases ok
  | some c =>
    obtain ⟨fs,ft,tail⟩ := Assign.bind_some_iff.mp hit
    split at tail
    next good =>
      obtain ⟨cs,src,rest⟩ := Assign.bind_some_iff.mp tail
      obtain ⟨claim,group,done⟩ := Assign.bind_some_iff.mp rest
      split at done
      next => cases done
      next no =>
        cases done
        exact ⟨cs,fs,c,(exact_bmp src).1,(exact_bmp src).2,(exact_input ft).1,good,
          shaped group,fun _ yes => no yes.checked⟩
    next => cases tail

end JsProof.Objects.RegExpModeHeader
