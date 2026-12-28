import Test262RegExpProtocolRows

/-! Resolve the computed symbol at the use site. A direct literal and
a borrowed call have different order of evaluation. A borrowed call
uses undefined for either omitted argument. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.RegExpProtocol.Parser
open TypedArrayBrands (Reader Tokens)
open RegExpWord.Parser (fresh)
open StringCast (Fields Entry)

def entry : Reader Entry
  | .colon :: .word "function" :: .lp :: .rp :: .lc ::
      .word "throw" :: .word "new" :: .word "Test262Error" ::
      .lp :: .text _ :: .rp :: tail => do
    return (.method ⟨none,.error⟩,← BigIntMethod.Parser.blockEnd tail)
  | xs => RegExpThrow.Parser.field xs

def fields (seen : List Objects.Key) : Nat → Reader Fields
  | _,.rc :: xs => some ([],xs)
  | k+1,ts => do
    let (name,tail) ← StringCast.Parser.key ts
    guard (!seen.contains name)
    let (item,tail) ← entry tail
    match tail with
    | .rc :: xs => return ([(name,item)],xs)
    | .comma :: xs =>
      let (rest,last) ← fields (name :: seen) k xs
      return ((name,item) :: rest,last)
    | _ => none
  | _,_ => none

def declaration : Reader (Option String × Option Fields)
  | .word "var" :: .word id :: .gt :: .lc :: xs => do
    guard (fresh ["arguments","eval"] id)
    let (fs,.semi :: tail) ← fields [] 3 xs | none
    return ((some id,some fs),tail)
  | ts => some ((none,none),ts)

def kind : String → Option Kind
  | "search" => some .search
  | "match" => some .matches
  | "replace" => some .replace
  | "split" => some .split
  | _ => none

def computed (k : Kind) : Tokens → Option Tokens
  | .lb :: .word "Symbol" :: .dot :: .word name :: .rb :: xs => do
    guard (kind name = some k)
    return xs
  | _ => none

def operand (ref : Option String) : Reader Operand
  | .word "Symbol" :: .dot :: .word name :: xs => do return (.symbol (← kind name),xs)
  | ts => do
    if let some (d,xs) := BoxedMethod.Parser.literal ts then return (.primitive d,xs)
    let .word name :: xs := ts | none
    guard (ref = some name)
    return (.reference,xs)

def argument (ref : Option String) : Reader Operand
  | .rp :: xs => some (.primitive .undef,xs)
  | ts => do
    let (v,.rp :: xs) ← operand ref ts | none
    return (v,xs)

def args (ref : Option String) : Reader (Target × Operand)
  | .rp :: xs => some ((.borrowed (.primitive .undef),.primitive .undef),xs)
  | ts => do
    let (v,tail) ← operand ref ts
    match tail with
    | .rp :: xs => return ((.borrowed v,.primitive .undef),xs)
    | .comma :: xs =>
      let (x,tail) ← argument ref xs
      return ((.borrowed v,x),tail)
    | _ => none

def application (k : Kind) (ref : Option String) : Reader (Target × Operand)
  | .word "RegExp" :: .dot :: .word "prototype" :: xs => do
    let .dot :: .word "call" :: .lp :: tail ← computed k xs | none
    args ref tail
  | .word pattern :: xs => do
    let pat ← RegExpSyntax.literal pattern
    let .lp :: tail ← computed k xs | none
    let (arg,rest) ← argument ref tail
    return ((.literal pat,arg),rest)
  | _ => none

end JsProof.Test262.RegExpProtocol.Parser
