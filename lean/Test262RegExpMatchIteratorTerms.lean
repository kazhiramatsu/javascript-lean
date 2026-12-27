import Test262RegExpMatchIteratorRun
import Test262RegExpWordInput

/-! The argument binding and the validator name are distinct when
the argument is converted from an object. Returning a prior immutable
string is the only permitted conversion body here. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpMatchIterator.Parser
open RegExpMatch (Literal)
open RegExpMatchInput (Change)
open RegExpWord.Parser (fresh expected)
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd)
open Values (Text)

structure Info where
  regexp : String
  literal : Literal
  name : String
  subject : Text

def receiver (used : List String) : Reader (String × Literal)
  | .word "var" :: .word r :: .gt :: .word pattern :: .semi :: xs => do
    guard (fresh used r)
    return ((r,← Literal.read pattern),xs)
  | _ => none

def subject (used : List String) : Reader (String × Text)
  | .word "var" :: .word name :: .gt :: .text s :: .semi :: xs => do
    guard (fresh used name)
    return ((name,s),xs)
  | _ => none

def compare (info : Info) (arg : String) (change : Change) : Reader Row
  | .word "assert" :: .dot :: .word "compareIterator" :: .lp :: .word base ::
      .lb :: .word "Symbol" :: .dot :: .word "matchAll" :: .rb :: .lp ::
      .word name :: .rp :: xs => do
    guard (base = info.regexp ∧ name = arg)
    let (tests,tail) ← expected ⟨info.regexp,false,info.name,info.subject⟩ xs
    return (⟨info.literal,change,info.subject,tests⟩,tail)
  | _ => none

def binding (name : String) : Reader String
  | .word "var" :: .word arg :: .gt :: .lc :: .word "toString" ::
      .lp :: .rp :: .lc :: .word "return" :: .word ref :: xs => do
    guard (fresh [name] arg ∧ ref = name)
    let .rc :: .semi :: tail ← blockEnd xs | none
    return (arg,tail)
  | _ => none

def converted (ts : Tokens) : Option (Row × Tokens) := do
  let ((name,s),tail) ← subject [] ts
  let (arg,rest) ← binding name tail
  let ((r,p),xs) ← receiver [name,arg] rest
  compare ⟨r,p,name,s⟩ arg .argument xs

def property : Reader Change
  | .text text :: .rc :: .rp :: .semi :: tail => some (.flags text false,tail)
  | .lc :: .word "toString" :: .lp :: .rp :: .lc :: .word "return" :: .text text :: xs => do
    let .rc :: .rc :: .rp :: .semi :: tail ← blockEnd xs | none
    return (.flags text true,tail)
  | _ => none

def change (r : String) : Reader Change
  | .word obj :: .dot :: .word "constructor" :: .gt :: .word "undefined" :: .semi :: tail => do
    guard (obj = r)
    return (.constructor,tail)
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word obj :: .comma ::
      .text k :: .comma :: .lc :: .word "value" :: .colon :: tail => do
    guard (obj = r ∧ Objects.Key.string k = Objects.Strings.Protocol.flags)
    property tail
  | _ => none

def direct (ts : Tokens) : Option (Row × Tokens) := do
  let ((r,p),tail) ← receiver [] ts
  let (op,tail) ← change r tail
  let ((name,s),tail) ← subject [r] tail
  compare ⟨r,p,name,s⟩ name op tail

end JsProof.Test262.RegExpMatchIterator.Parser
