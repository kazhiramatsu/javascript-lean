import Test262IntlDateEdgeRead
import ObjectIntlDateStringRange
import Test262NumericText

/-!
Parse the Date constructor, the object assertion and all RangeError assertions. No inference from filenames. Check full canonical UTC spelling and Number conversion independently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateString
open Values Objects


open TemporalLex (take string)
abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalLex.lexAll

structure Program where
  range : Bool
  parts : Bool
  source : Text
  deriving Repr, Lean.ToExpr

def check (method : String) (args : List Runtime.Lexeme) : Tokens → Option Tokens :=
  take ([.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,
    .word "function",.lp,.rp,.lc,.word "dtf",.dot,.word method,.lp] ++ args ++
    [.rp,.semi,.rc,.rp,.semi])

def reader (range parts : Bool) (ts : Tokens) : Option Program := do
  let kind := if range then "const" else "var"
  let t ← take [.word kind,.word "dtf",.eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",
    .lp,.rp,.semi,.word kind,.word "dateTimeString",.eq] ts
  let (str,t) ← string t
  let ctor : List Runtime.Lexeme := [.word "new",.word "Date",.lp,.word "dateTimeString",.rp]
  let t ← take [.semi] t
  let t ← if range then take ([.word kind,.word "date",.eq] ++ ctor ++ [.semi]) t else some t
  let t ← take ([.word "assert",.dot,.word "notSameValue",.lp] ++
    (if range then [.word "date"] else ctor) ++ [.comma,.word "NaN",.rp,.semi]) t
  let method := IntlDateEdge.method range parts
  let t ← if range then do
      let t ← check method [.word "dateTimeString",.comma,.word "date"] t
      check method [.word "date",.comma,.word "dateTimeString"] t
    else check method [.word "dateTimeString"] t
  guard t.isEmpty
  return ⟨range,parts,str⟩

def parse (ts : Tokens) : Option Program :=
  reader false false ts <|> reader false true ts <|> reader true false ts <|> reader true true ts

def millis (s : Text) : Option Nat :=
  match Dates.Canonical.parse s with
  | some (.finite (.ofNat n)) => some n
  | _ => none

def verify (p : Program) : Bool :=
  (millis p.source).isSome && decide (NumericText.toNumber p.source = some .nan)

theorem verifiedSource {p} (ok : verify p = true) :
    ∃ n : Nat, Dates.Canonical.Parsed p.source (.finite n) ∧
      NumericText.toNumber p.source = some .nan := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨h,nan⟩ := ok
  unfold millis at h
  split at h
  · next n hit => exact ⟨n,Dates.Canonical.parsed hit,nan⟩
  · cases h

end JsProof.Test262.IntlDateString
