import Test262RegExpUnicodeScan
import ObjectRegExpIdentifierFault

/-! Keep the byte spelling of regexp escapes distinct from JS string
escapes. The shared UTF-8 decoder receives protected backslashes.
Dot names have a separate token type and cannot be confused with a
quoted string or a keyword through Unicode escaping. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNameScan
open Values (Text)
abbrev Chars := List Char

inductive Kind where
  | literal (source flags : Text)
  | member (name : Text)
  | word (name : String)
  | text (s : Text)
  | decimal (index : Nat)
  | lp | rp | lb | rb | gt | semi | comma | dot
  deriving Lean.ToExpr

abbrev Tokens := List Kind
abbrev Reader (A : Type) := Tokens → Option (A × Tokens)

def protect : Chars → Chars
  | [] => ['"']
  | '\\' :: cs => '\\' :: '\\' :: protect cs
  | '"' :: cs => '\\' :: '"' :: protect cs
  | c :: cs => c :: protect cs

def utf16 (cs : Chars) : Option Text := do
  let (s,[]) ← Text.quoted '"' (protect cs) | none
  return s

theorem decoded (ok : utf16 cs = some s) :
    Text.Characters '"' (protect cs) s [] ∧ s.Valid := by
  unfold utf16 at ok
  cases h : Text.quoted '"' (protect cs) with
  | none => rw [h] at ok;cases ok
  | some p =>
    obtain ⟨v,tail⟩ := p
    rw [h] at ok
    cases tail with
    | nil => cases ok;exact ⟨(Text.quoted_iff.mp h).2,Text.quoted_valid h⟩
    | cons => cases ok

def extended (c : Char) :=
  c.toNat ≥ 128 || c == '\\' || c == '{' || c == '}'

def component (c : Char) := idPart c || extended c

def word (c : Char) (cs : Chars) : Option (Kind × Chars) := do
  let spelling := c :: cs.takeWhile component
  let tail := cs.dropWhile component
  if spelling.any extended then return (.member (← utf16 spelling),tail)
  return (.word (String.ofList spelling),tail)

def property : Kind → Option Text
  | .member name => some name
  | .word name => some ((bytes name).map Char.toNat)
  | _ => none

def key (token : Kind) : Option Text := do
  Objects.RegExpIdentifier.decode false (← property token)

theorem key_read (ok : key token = some k) : ∃ raw, property token = some raw ∧
    Objects.RegExpIdentifier.Denotes false raw k := by
  unfold key at ok
  cases h : property token with
  | none => rw [h] at ok;cases ok
  | some raw =>
    rw [h] at ok
    exact ⟨raw,rfl,Objects.RegExpIdentifier.decode_iff.mp ok⟩

def atom : Char → Chars → Option (Kind × Chars)
  | '(',cs => some (.lp,cs)
  | ')',cs => some (.rp,cs)
  | '[',cs => some (.lb,cs)
  | ']',cs => some (.rb,cs)
  | '=',cs => some (.gt,cs)
  | ';',cs => some (.semi,cs)
  | ',',cs => some (.comma,cs)
  | '.',cs => some (.dot,cs)
  | c,cs => do
    if idStart c || extended c then return ← word c cs
    if c = '"' ∨ c = '\'' then
      let (s,tail) ← Text.quoted c cs
      return (.text s,tail)
    guard (digit c)
    let some (.decimal n,_,tail) := DataViewNumericScan.atom false c cs | none
    return (.decimal n,tail)

end JsProof.Test262.RegExpNameScan
