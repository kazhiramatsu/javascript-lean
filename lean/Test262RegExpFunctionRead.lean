import Test262RegExpFunctionRun
import Test262GlobalNames

/-! Only the final, named, parameterless FunctionDeclaration is
admitted. Its exact ASCII source, including comments and line endings
inside its token range, comes from the body used by the lexer. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpFunction
open TypedArrayBrands (Reader Tokens)
open Objects
open Values (Text)
abbrev lexAll := RegExpScan.lexAll

def span (body : String) (first last : Nat) : Text :=
  (((bytes body).drop first).take (last+1-first)).map Char.toNat

def head (name : String) (xs : Tokens) : Option (String × RegExpSyntax.Literal × Tokens) := do
  let .word "var" :: .word arg :: .semi :: .word "var" :: .word r ::
      .gt :: .word literal :: .semi :: rest := xs | none
  guard (name = arg ∧ name ≠ r)
  guard (Realm.scriptIdentifier name && Realm.scriptIdentifier r)
  return (r,← RegExpSyntax.literal literal,rest)

def close : Tokens → Bool
  | [.rp,.semi] | [.comma,.text _,.rp,.semi] => true
  | _ => false

def comparison (name r : String) : Tokens → Option Expect
  | .word self :: .dot :: .word "exec" :: .lp :: .word arg :: .rp ::
      .word "!==" :: .word "null" :: tail => do
    guard (self = r ∧ arg = name ∧ close tail = true)
    return .compare
  | .word "true" :: xs => if close xs then some (.test true) else none
  | .word "false" :: xs => if close xs then some (.test false) else none
  | _ => none

def observation (name r : String) : Tokens → Option Expect
  | .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word self :: .dot :: .word method :: .lp :: .word arg :: .rp :: .comma :: xs => do
    guard (self = r ∧ arg = name)
    match method,xs with
    | "exec",.word "null" :: tail => if close tail then some .miss else none
    | "test",ts => comparison name r ts
    | _,_ => none
  | _ => none

structure Slice where
  name : String
  start : Nat
  last : Nat
  before : Lex.Tokens

def tail (ts : Lex.Tokens) : Option Slice :=
  match ts.reverse with
  | ⟨.rc,b,_⟩ :: ⟨.lc,_,_⟩ :: ⟨.rp,_,_⟩ :: ⟨.lp,_,_⟩ ::
      ⟨.word name,_,_⟩ :: ⟨.word "function",a,_⟩ :: rev =>
    some ⟨name,a,b,rev.reverse⟩
  | _ => none

def parse (body : String) (ts : Lex.Tokens) : Option Program := do
  let s ← tail ts
  if s.start < s.last ∧ s.last < (bytes body).length then
    let (receiver,literal,rest) ← head s.name (s.before.map Lex.Token.kind)
    let expect ← observation s.name receiver rest
    return ⟨s.name,receiver,span body s.start s.last,literal,expect⟩
  else none

def Recorded (body : String) (ts : Lex.Tokens) (p : Program) :=
  ∃ s, tail ts = some s ∧ s.name = p.name ∧ s.start < s.last ∧ s.last < (bytes body).length ∧
    p.source = span body s.start s.last

theorem recorded (ok : parse body ts = some p) : Recorded body ts p := by
  obtain ⟨s,slice,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next bound =>
    obtain ⟨⟨_,_,_⟩,_,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,_,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨s,slice,rfl,bound.1,bound.2,rfl⟩
  next => cases rest

end JsProof.Test262.RegExpFunction
