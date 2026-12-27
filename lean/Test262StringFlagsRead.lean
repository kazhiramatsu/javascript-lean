import Test262StringFlagsLiteral

/-! Each local can only be observed in its own block. Mutations to
RegExp.prototype survive the entire sequence of assertions. Hooks
with unrelated names are distinct, even when the error class matches. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12500

namespace JsProof.Test262.StringFlags
abbrev lexAll := StringFlagsScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close blockEnd)
open Values (Datum)
open Objects.Strings.Protocol (Method)

def use (known : Option (String × Literal)) : Reader Literal := fun ts => do
  if let some (id,rx) := known then
    let .word subject :: tail := ts | none
    guard (id = subject)
    return (rx,tail)
  token ts

def ending (m : Method) : Reader Datum
  | .rp :: rest => some (.undef,rest)
  | .comma :: rest => do
    guard (m = .replaceAll)
    let (d,.rp :: tail) ← BoxedMethod.Parser.literal rest | none
    return (d,tail)
  | _ => none

def assertion (known : Option (String × Literal)) (update : Update) : Reader Block
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word expected :: .comma :: xs => do
    let .text s :: .dot :: .word key :: .lp :: start ← BoxedMethod.Parser.callback xs | none
    let m ← StringHook.Parser.method key
    guard m.global
    let (rx,rest) ← use known start
    let (d,more) ← ending m rest
    let tail ← close none (← blockEnd more)
    return (⟨rx,update,m,s,d,← StringScripts.Parser.error expected⟩,tail)
  | _ => none

def blocks : Nat → List String → Tokens → Option Program
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,used,.word kw :: .word name :: .gt :: xs => do
    guard ((kw = "var" ∨ kw = "let" ∨ kw = "const") ∧ JsProof.Test262.Realm.scriptIdentifier name ∧
      !used.contains name)
    let (rx,.semi :: more) ← token xs | none
    let (patch,tail) ← change (some name) more
    let (b,rest) ← assertion (some (name,rx)) (.own patch) tail
    return b :: (← blocks n (name :: used) rest)
  | n+1,used,xs => do
    let (update,tail) := match change none xs with
      | some (c,tail) => (Update.inherited c,tail)
      | none => (Update.none,xs)
    let (b,rest) ← assertion none update tail
    return b :: (← blocks n used rest)

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let b :: bs ← Parser.blocks ts.length [] (StringScripts.Parser.kinds false ts) | none
  return b :: bs

end JsProof.Test262.StringFlags
