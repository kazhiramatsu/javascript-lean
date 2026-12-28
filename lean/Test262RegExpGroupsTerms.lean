import Test262RegExpGroupsRun

/-! Unique ordinary data properties and one captured value at a
time. Both function expressions close over existing script names.
No local declaration or accessor can hide a captured binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpGroups.Parser
open Objects (Key)
open TypedArrayBrands (Reader Tokens)
open BoxedMethod.Parser (literal)
open RegExpWord.Parser (fresh)
open RegExpCallback.Parser (fixed)
open RegExpResult.Parser (members key)
open BigIntMethod.Parser (blockEnd)

def item (group : String) (ts : Tokens) : Option (Item × Tokens) := do
  if let .word name :: xs := ts then
    if name = group then return (.reference,xs)
  let (d,tail) ← literal ts
  return (.datum d,tail)

def field (name : String) (ts : Tokens) : Option ((Key × Item) × Tokens) := do
  let (k,.colon :: tail) ← key ts | none
  guard (k = Objects.Assign.lengthKey ∨ k = Objects.RegExpUnit.indexKey ∨
    k = Objects.RegExpUnit.groupsKey ∨ k.arrayIndex.isSome)
  let (e,rest) ← item name tail
  return ((k,e),rest)

def matcher (group : String) : Reader (String × RegExpSyntax.Literal × Fields)
  | .word "var" :: .word name :: .gt :: .word pat :: .semi ::
      .word rx :: .dot :: .word "exec" :: .gt :: .word "function" :: .lp :: .rp ::
      .lc :: .word "return" :: .lc :: xs => do
    guard (fresh (group :: fixed) name ∧ name = rx)
    let source ← RegExpSyntax.literal pat
    guard (!source.flags.contains 103)
    let (fields,tail) ← members (field group) [] 32 xs
    let .semi :: rest ← blockEnd tail | none
    return ((rx,source,fields),rest)
  | _ => none

def declarations (rx group : String) : Reader Names
  | .word "var" :: .word count :: .gt :: .decimal 0 :: .semi ::
      .word "var" :: .word last :: .semi :: xs => do
    guard (fresh (rx :: group :: fixed) count ∧ fresh (count :: rx :: group :: fixed) last)
    return (⟨group,count,last⟩,xs)
  | _ => none

def assignment (n : Names) : Tokens → Option Tokens
  | .word bump :: .question :: .semi :: .word target :: .gt ::
      .word "arguments" :: .lb :: .word "arguments" :: .dot :: .word "length" ::
      .sign true :: .decimal 1 :: .rb :: tail => do
    guard (bump = n.count ∧ target = n.last)
    let .semi :: rest ← blockEnd tail | none
    return rest
  | _ => none

def callback (rx : String) (n : Names) : Reader String
  | .word "var" :: .word name :: .gt :: .word "function" :: .lp :: .rp :: .lc :: xs => do
    guard (fresh (n.last :: n.count :: n.group :: rx :: fixed) name)
    return (name,← assignment n xs)
  | _ => none

end JsProof.Test262.RegExpGroups.Parser
