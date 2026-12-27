import Test262ProtocolPropertyCheck
import Test262SymbolDescriptorRead
import Test262StringCreationScan

/-! Computed symbol keys remain distinct from literal bracketed names.
The common descriptor reader excludes duplicate and effectful fields. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.ProtocolSymbols
open TypedArrayBrands (Reader Tokens)

def selected (root : String) : Reader Method
  | .lb :: .word "Symbol" :: .dot :: .word name :: .rb :: xs => do
    return (← resolve root name,xs)
  | _ => none

def member : Reader Method
  | .word root :: .dot :: .word "prototype" :: xs => selected root xs
  | _ => none

end JsProof.Test262.ProtocolSymbols

namespace JsProof.Test262.ProtocolProperty
open TypedArrayBrands (Reader Tokens)
open ProtocolSymbols
open JsProof.Test262.Properties (Field)
abbrev lexAll := StringCreationScan.lexAll

def location : Reader (Method × Field)
  | .word root :: .dot :: .word "prototype" :: .comma :: .word "Symbol" ::
      .dot :: .word name :: xs => do
    return ((← resolve root name,.method),xs)
  | ts => do
    let (method,.comma :: .text field :: xs) ← member ts | none
    if field = Assignments.ascii "name" then return ((method,.name),xs)
    guard (field = Assignments.ascii "length")
    return ((method,.length),xs)

def read : Tokens → Option Program
  | .word "verifyProperty" :: .lp :: xs => do
    let ((m,f),.comma :: .lc :: rest) ← location xs | none
    let d ← SymbolDescriptor.Parser.readFields 4 {} rest
    return ⟨m,f,d.value,← d.writable,← d.enumerable,← d.configurable⟩
  | _ => none

def parse (ts : Lex.Tokens) := read (ts.map Lex.Token.kind)

end JsProof.Test262.ProtocolProperty
