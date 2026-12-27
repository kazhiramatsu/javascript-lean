import Test262StringPoisonFields

/-! The two uses of the poison binding must denote the same object.
Getter observations and the terminal zero-use observation track the
declared variables. Reassignment cannot create a new name. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.StringPoison.Parser
open Objects
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd close)

def header : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "typeof" ::
    .word "String" :: .dot :: .word "prototype" :: .dot :: .word "replaceAll" ::
    .comma :: .text kind :: xs => do
    guard (kind = Assignments.ascii "function")
    close none xs
  | xs => some xs

def throws (env : Env) : Reader Statement
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word error :: .comma :: xs => do
    let (_,name) ← env.guardPair
    let .text _ :: .dot :: .word "replaceAll" :: .dot :: .word "call" :: .lp ::
      .word recv :: .comma :: .word pattern :: .comma :: .word extra :: .rp :: tail ←
      BoxedMethod.Parser.callback xs | none
    guard (env.objects.contains pattern && name == recv && name == extra)
    return (.assertThrows pattern (← StringScripts.Parser.error error),
      ← close none (← blockEnd tail))
  | _ => none

def count : Reader (String × Nat)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word name ::
      .comma :: .decimal n :: xs => do
    guard (n ≤ 9007199254740991)
    return ((name,n),← close none xs)
  | _ => none

def descriptorKey : Reader Key
  | .text k :: rest => do
    guard (k = Assignments.ascii "flags")
    return (Strings.Protocol.flags,rest)
  | ts => symbol ts

def attr (env : Env) : Reader StringFlags.Attribute
  | .word "get" :: .lp :: .rp :: .lc :: rest => do
    let (body,tail) ← getter env rest
    return (.getter body,tail)
  | ts => StringFlags.Parser.data ts

def update (env : Env) : Reader Statement
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word name :: .comma :: xs => do
    guard (env.objects.contains name)
    let (k,.comma :: .lc :: tail) ← descriptorKey xs | none
    let (d,rest) ← attr env tail
    return (.define name k d,← StringFlags.Parser.closeDescriptor rest)
  | .word name :: .dot :: .word "flags" :: .gt :: .lc :: xs => do
    guard (env.objects.contains name)
    let (fields,.semi :: tail) ← entries env [] 5 xs | none
    return (.overwrite name fields,tail)
  | .word name :: .gt :: xs => do
    if env.counter == some name then
      let .decimal 0 :: .semi :: rest := xs | none
      return (.reset,rest)
    if env.cell == some name then
      let (d,.semi :: rest) ← BoxedMethod.Parser.literal xs | none
      return (.capture d,rest)
    guard (env.objects.contains name)
    let (x,rest) ← source env xs
    return (.bind name x,rest)
  | ts =>
    if let some ((name,n),tail) := count ts then do
      guard (env.counter = some name)
      return (.count n,tail)
    else throws env ts

end JsProof.Test262.StringPoison.Parser
