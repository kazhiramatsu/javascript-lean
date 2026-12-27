import Test262SymbolAutoBoxRun

/-! Immediate dot names, computed text concatenation, numeric keys
and well-known symbols. Only the local binding of this block can be
a receiver. No accessor, getter, eval or implicit coercion of user
objects is permitted while evaluating the key or the right-hand side. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.SymbolAutoBox
abbrev lexAll := DataViewNumericScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd close)

def binding : Reader (String × Option Values.Text)
  | .word kind :: .word name :: .gt :: .word "Symbol" :: .lp :: xs => do
    guard ((kind = "var" ∨ kind = "const" ∨ kind = "let") ∧ Realm.scriptIdentifier name)
    match xs with
    | .text d :: .rp :: .semi :: rest => return ((name,some d),rest)
    | .rp :: .semi :: rest => return ((name,none),rest)
    | _ => none
  | _ => none

def field : Reader Property
  | .dot :: .word name :: xs => do
    guard (identifier name)
    return (.text (Assignments.ascii name),xs)
  | .lb :: .text a :: .rb :: xs => some (.text a,xs)
  | .lb :: .text a :: .sign false :: .text b :: .rb :: xs => some (.concat a b,xs)
  | .lb :: .word "Symbol" :: .dot :: .word name :: .rb :: xs => do
    return (.constant (← Symbols.lookup name),xs)
  | .lb :: xs => do
    let (.number n,.rb :: rest) ← BigIntConversion.Parser.literal xs | none
    return (.numeric n,rest)
  | _ => none

def reference (name : String) : Reader Property
  | .word base :: xs => do
    guard (base = name)
    field xs
  | _ => none

def write (name : String) : Reader (Property × Values.Datum) := fun xs => do
  let (k,.gt :: xs) ← reference name xs | none
  let (v,rest) ← BigIntConversion.Parser.literal xs
  return ((k,v),rest)

def command (name : String) : Reader Command
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    if let some ((key,rhs),.comma :: tail) := write name xs then
      let (expected,rest) ← BigIntConversion.Parser.literal tail
      return (⟨key,.write rhs (.same expected)⟩,← close none rest)
    let (key,.comma :: tail) ← reference name xs | none
    let (expected,rest) ← BigIntConversion.Parser.literal tail
    return (⟨key,.observe expected⟩,← close none rest)
  | xs => do
    let ((key,rhs),.semi :: rest) ← write name xs | none
    return (⟨key,.write rhs .ignore⟩,rest)

def statements (name : String) : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,xs => do
    let (cmd,rest) ← command name xs
    return cmd :: (← statements name n rest)

def groups : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,.word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma ::
    .word "function" :: .lp :: .rp :: .lc :: xs => do
    let ((name,d),xs) ← binding xs
    let ((key,rhs),tail) ← write name xs
    let rest ← close none (← blockEnd tail)
    return ⟨name,d,[⟨key,.write rhs .caught⟩]⟩ :: (← groups n rest)
  | _,_ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let input := BigIntMethod.kinds false ts
  if let some ((name,d),xs) := Parser.binding input then
    return [⟨name,d,← Parser.statements name xs.length xs⟩]
  Parser.groups input.length input

end JsProof.Test262.SymbolAutoBox
