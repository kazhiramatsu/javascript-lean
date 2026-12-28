import Test262RegExpNameMatchState
import Test262RegExpNameAccessTerms
import Test262GlobalNames

/-! Two global string vars and a distinct mutable result. A match
expression may use either input and only its freshly parsed literal.
A result selection is a named dot access or a numeric array index. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNameMatch.Parser
open RegExpNameScan (Tokens Reader)
open RegExpNameAccess.Parser (field endAssert)

def safe (h : Header) :=
  Realm.scriptIdentifier h.first.name && Realm.scriptIdentifier h.second.name &&
    Realm.scriptIdentifier h.result && decide (h.first.name ≠ h.second.name ∧
      h.first.name ≠ h.result ∧ h.second.name ≠ h.result)

def header : Reader Header
  | .word "var" :: .word a :: .gt :: .text s :: .semi ::
      .word "var" :: .word b :: .gt :: .text t :: .semi ::
      .word "let" :: .word r :: .gt :: .word "null" :: .semi :: tail => do
    let h : Header := ⟨⟨a,s⟩,⟨b,t⟩,r⟩
    if safe h then return (h,tail)
    none
  | _ => none

def expression (h : Header) : Reader Expression
  | .word name :: .dot :: .word "match" :: .lp :: .literal pattern f :: .rp :: tail => do
    guard (name = h.first.name ∨ name = h.second.name)
    guard (RegExpNameGrammar.compile pattern f).isSome
    return (⟨name,pattern,f⟩,tail)
  | _ => none

def target : Reader Selection
  | .lb :: .decimal n :: .rb :: tail => do
    guard (n ≤ 128)
    return (.index n,tail)
  | .dot :: .word "groups" :: .dot :: name :: tail => do
    return (.field (← field name),tail)
  | _ => none

def observation (ts : Tokens) : Option (Expect × Tokens) := do
  let (q,.comma :: .text expected :: more) ← target ts | none
  let (_,tail) ← endAssert more
  return (⟨q,expected⟩,tail)

def statement (h : Header) : Reader Statement
  | .word name :: .gt :: tail => do
    guard (name = h.result)
    let (p,.semi :: rest) ← expression h tail | none
    return (.write p,rest)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word name :: rest => do
    if name = h.result then
      let (e,tail) ← observation rest
      return (.saved e,tail)
    let (p,ts) ← expression h (.word name :: rest)
    let (e,tail) ← observation ts
    return (.direct p e,tail)
  | _ => none

end JsProof.Test262.RegExpNameMatch.Parser
