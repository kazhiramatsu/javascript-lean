import Test262RegExpSplitSpeciesRun
import Test262RegExpMatchErrorTerms

/-! Keep a direct property write, a write on a named holder and a
write through a constructor reference syntactically distinct. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpSplitSpecies.Parser
open TypedArrayBrands (Reader Tokens)
open RegExpMatchError.Parser (raiseBody)
open RegExpProtocol.Parser (computed operand)

inductive Target where
  | constructor
  | named (ref : String)
  | member

structure Names where
  base : String
  target : Target
  borrowed : Bool
  result : Option String

def value (method : Bool) : Reader Input
  | .lc :: .rc :: .semi :: tail => some (.object,tail)
  | .word "Date" :: .dot :: .word "now" :: .semi :: tail => some (.clock,tail)
  | .word "function" :: xs => do
    guard method
    let .semi :: tail ← raiseBody xs | none
    return (.poison,tail)
  | xs => do
    let (arg,.semi :: tail) ← operand none xs | none
    return (.operand arg,tail)

def property : Reader Input
  | .lb :: .word "Symbol" :: .dot :: .word "species" :: .rb :: .gt :: xs =>
    value true xs
  | _ => none

def write (n : Names) : Reader Input
  | .word id :: .dot :: .word "constructor" :: xs => do
    guard (n.base = id)
    match n.target,xs with
    | .constructor,.gt :: tail => value false tail
    | .member,_ => property xs
    | _,_ => none
  | .word id :: xs => do
    let .named ref := n.target | none
    guard (id = ref)
    property xs
  | _ => none

def subject (borrowed : Bool) : Reader (Option Values.Text)
  | .rp :: tail => some (none,tail)
  | .text text :: .rp :: tail => if borrowed then none else some (some text,tail)
  | .comma :: .text text :: .rp :: tail => if borrowed then some (some text,tail) else none
  | _ => none

def invoke (n : Names) : Reader (Option Values.Text)
  | .word "RegExp" :: .dot :: .word "prototype" :: xs => do
    let .dot :: .word "call" :: .lp :: .word name :: tail ← computed .split xs | none
    guard (n.borrowed ∧ n.base = name)
    subject true tail
  | .word name :: xs => do
    guard (!n.borrowed ∧ n.base = name)
    let .lp :: tail ← computed .split xs | none
    subject false tail
  | _ => none

end JsProof.Test262.RegExpSplitSpecies.Parser
