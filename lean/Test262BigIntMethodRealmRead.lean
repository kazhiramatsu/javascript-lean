import Test262BigIntMethodRealmRun

/-! A single host allocation and foreign Object(BigInt(...)) binding.
The right-hand identifiers must resolve to the allocated foreign global.
The invoked method path is evaluated in the calling Script. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.BigIntMethodRealm
open TypedArrayBrands (Reader Tokens)
open BigIntMethod (Method)
open BigIntMethod.Parser (owner close defaultArg args)

abbrev lexAll := DataViewNumericScan.lexAll

def global : Reader String
  | .word "var" :: .word idn :: .gt :: .word "$262" :: .dot :: .word "createRealm" ::
    .lp :: .rp :: .dot :: .word "global" :: .semi :: tail =>
    if Realm.scriptIdentifier idn then some (idn,tail) else none
  | _ => none

def create (source : String) : Reader (String × Objects.Value)
  | .word "var" :: .word name :: .gt :: .word outer :: .dot :: .word "Object" ::
    .lp :: .word inner :: .dot :: .word "BigInt" :: .lp :: xs => do
    guard (Realm.scriptIdentifier name && name != source && outer == source && inner == source)
    let (v,.rp :: .rp :: .semi :: tail) ← BigIntWidth.Parser.primitiveValue xs | none
    return ((name,v),tail)
  | _ => none

def argument (m : Method) : Reader BigIntWidth.Input
  | .rp :: tail => some (defaultArg,tail)
  | .comma :: tail => args m tail
  | _ => none

def assertion (name : String) (x : Objects.Value) : Tokens → Option Program
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let (method,.dot :: .word "call" :: .lp :: .word receiver :: xs) ← owner xs | none
    guard (receiver = name)
    let (radix,.comma :: xs) ← argument method xs | none
    let (.value expected,tail) ← BigIntMethod.Parser.result xs | none
    let [] ← close none tail | none
    return ⟨x,method,radix,expected⟩
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  let (name,rest) ← global (ts.map (·.kind))
  let ((binding,x),tail) ← create name rest
  assertion binding x tail

end JsProof.Test262.BigIntMethodRealm
