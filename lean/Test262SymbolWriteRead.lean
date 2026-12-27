import Test262SymbolWriteRun

/-! The base and every later receiver use one lexical binding. Only
symbol-producing expressions are permitted in the initializer. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.SymbolWrite

abbrev lexAll := DataViewNumericScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd close)
open SymbolPrototype (Member)

def field : Reader Member
  | .dot :: .word "description" :: tail => some (.description,tail)
  | xs => SymbolMethod.Parser.member xs

def assignment (name : String) : Reader (Member × Values.Datum)
  | .word base :: xs => do
    guard (base = name)
    let (m,.gt :: rest) ← field xs | none
    let (v,tail) ← BigIntConversion.Parser.literal rest
    return ((m,v),tail)
  | _ => none

def assigned (name : String) : Reader Write
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma ::
    .word "function" :: .lp :: .rp :: .lc :: xs => do
    let ((m,v),rest) ← assignment name xs
    return (⟨m,v,.caught⟩,← close none (← blockEnd rest))
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let ((m,v),.comma :: rest) ← assignment name xs | none
    let (expected,tail) ← BigIntConversion.Parser.literal rest
    return (⟨m,v,.same expected⟩,← close none tail)
  | xs => do
    let ((m,v),.semi :: rest) ← assignment name xs | none
    return (⟨m,v,.ignore⟩,rest)

def next (name : String) (ts : Tokens) : Option (Command × Tokens) := do
  if let some (write,tail) := assigned name ts then return (.write write,tail)
  let .word "assert" :: .dot :: xs := ts | none
  let env : SymbolMethod.Parser.Scope := {vars := {locals := [(name,false)]}}
  let (q,rest) ← SymbolMethod.Parser.assertion env xs
  return (.test q,rest)

def commands (name : String) : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,xs => do
    let (c,tail) ← next name xs
    return c :: (← commands name n tail)

def allowed : SymbolRegistryScript.Expr → Bool
  | .invoke .current none _ | .invoke .current (some .intern) _
  | .literal (.token (.standard _)) => true
  | _ => false

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let .word kind :: .word name :: .gt :: xs := BigIntMethod.kinds false ts | none
  guard ((kind = "var" ∨ kind = "const") ∧ Realm.scriptIdentifier name)
  let (input,.semi :: rest) ← SymbolMethod.Parser.argument {} false xs | none
  guard (Parser.allowed input)
  let commands ← Parser.commands name rest.length rest
  guard (commands.any Command.writes)
  return ⟨name,input,commands⟩

end JsProof.Test262.SymbolWrite
