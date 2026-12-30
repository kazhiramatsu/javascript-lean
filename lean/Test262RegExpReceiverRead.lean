import Test262RegExpReceiverRun
import Test262RegExpArrowScan
import Test262GlobalNames

/-! Accept only dense literal lists and a single assertion whose
synchronous arrow reads the loop variable. Explicit method and error
names are parsed from source. Reject a line terminator before =>. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 21000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpReceiver
open Objects
open Objects.Iteration
open Objects.RegExpReceiver (Method primitive Rejects)
open SpeciesMeta (Family World root base fnProto symbol sees seen refers)
open PrimitiveHome (key)
open IntrinsicOwn (Reads)
open Symbols (Constant)
open Values (Datum)
open TypedArrayBrands (Tokens Reader)

abbrev lexAll := RegExpArrowScan.lexAll

def item : Reader Item
  | .word "Symbol" :: .dot :: .word id :: rest => do
    let c ← Symbols.constants.find? fun k => k.name == id
    return (.wellKnown c,rest)
  | .word "undefined" :: rest => some (.datum .undef,rest)
  | .word "true" :: rest => some (.datum (.flag true),rest)
  | .word "false" :: rest => some (.datum (.flag false),rest)
  | .word "null" :: rest => some (.datum .null,rest)
  | .text s :: rest => some (.datum (.text s),rest)
  | .decimal n :: rest =>
    if n ≤ 2^53 then some (.datum (.number (.ofNat n)),rest) else none
  | .sign true :: .decimal n :: rest =>
    if n ≤ 2^53 then some (.datum (.number (Values.Number.ofNat n).negate),rest) else none
  | .bigint n :: rest => some (.datum (.big n),rest)
  | _ => none

def items : Nat → List Item → Reader (List Item)
  | 0,_,_ => none
  | n+1,rev,ts => do
    let (x,t) ← item ts
    match t with
    | .rb :: u => return ((x :: rev).reverse,u)
    | .comma :: u => items n (x :: rev) u
    | _ => none

def target (s : String) : Option Bool :=
  if s == "TypeError" then some true else if s == "RangeError" then some false else none

def read : Tokens → Option Program
  | .word "for" :: .lp :: .word "var" :: .word binder :: .word "of" :: .lb :: ts => do
    guard (SpeciesMeta.safe binder)
    let (vs,.rp :: .lc :: .word "assert" :: .dot :: .word "throws" :: .lp :: .word ctor ::
      .comma :: .lp :: .rp :: .word "=>" :: .word "RegExp" :: .dot :: .word "prototype" ::
      .lb :: .word "Symbol" :: .dot :: .word name :: .rb :: .dot :: .word "call" ::
      .lp :: .word arg :: .rp :: .rp :: .semi :: [.rc]) ← items 16 [] ts | none
    guard (binder == arg)
    let m ← methods.find? fun m => (member m).name == name
    return ⟨binder,vs,m,← target ctor⟩
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  read (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpReceiver
