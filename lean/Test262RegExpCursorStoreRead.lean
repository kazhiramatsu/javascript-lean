import Test262RegExpCursorStoreRun

/-! Closed function body. Each identifier is checked against its
binding and the decimal scanner supplies the exact binary64 operand.
Descriptor and array probes consume every assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.RegExpCursorStore
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpExecArguments (read Saw saw)
open RegExpLiveCursor (place Placed placed safe)
open RegExpIterator (globalId functionPrototype)
open RegExpItems (objId)
open StringFlags (prototype)
open PrimitiveHome (key)
open BoxedBrand (link)
open IntrinsicOwn (getOwnDescriptor Fresh)
open RegExpSymbolCall (initial binding)
open RegExpCursor (Context Method)
open RegExpExec (lastKey)
open RegExpSyntax (Literal)
open RegExpSymbolCall (boolean fresh)

abbrev lexAll := RegExpArrowScan.lexAll

def header : Reader Header
  | .word "var"::.word flag::.gt::.word first::.semi::
    .word "var"::.word box::.gt::.lc::.word "valueOf"::.colon::
    .word "function"::.lp::.rp::.lc::.word n::.gt::.word value::.semi::
    .word "return"::.decimal k::.semi::.rc::.rc::.semi::
    .word "var"::.word rx::.gt::.word raw::.semi::
    .word "var"::.word desc::.comma::.word m::.semi::ts => do
    guard (fresh [] flag && fresh [flag] box && fresh [flag,box] rx &&
      fresh [flag,box,rx] desc && fresh [flag,box,rx,desc] m)
    guard (n = flag ∧ k ≤ 9007199254740991)
    let source ← RegExpSyntax.literal raw
    guard source.code.stateful
    return (⟨⟨desc,rx,m⟩,flag,box,← boolean first,← boolean value,k,source⟩,ts)
  | _ => none

def numeric (minus : Bool) : Reader Operand
  | .decimal n::ts => do return (.number (← Decimal.ofParts minus n 0),ts)
  | .fraction c e::ts => do return (.number (← Decimal.ofParts minus c e),ts)
  | _ => none

def operand (p : Header) : Reader Operand
  | .word s::ts => if s = p.box then some (.box,ts) else none
  | .sign true::ts => numeric true ts
  | ts => numeric false ts

def field (p : Header) (key : String) : Reader Bool
  | .word "assert"::.dot::.word "sameValue"::.lp::.word d::.dot::.word k::
    .comma::.word b::.rp::.semi::ts => do
    guard (d = p.names.desc ∧ k = key)
    return (← boolean b,ts)
  | _ => none

def data (p : Header) : Reader Operand
  | .word "assert"::.dot::.word "sameValue"::.lp::.word d::.dot::.word "value"::.comma::xs => do
    guard (d = p.names.desc)
    let (v,.rp::.semi::ts) ← operand p xs | none
    return (v,ts)
  | _ => none

def probe (p : Header) : Reader Line
  | .word "Object"::.dot::.word "getOwnPropertyDescriptor"::.lp::.word n::.comma::
    .text k::.rp::.semi::ts => do
    guard (n = p.names.rx ∧ k = (bytes "lastIndex").map Char.toNat)
    let (e,ts) ← field p "enumerable" ts
    let (c,ts) ← field p "configurable" ts
    let (v,ts) ← data p ts
    let (w,ts) ← field p "writable" ts
    return (.descriptor ⟨e,c,v,w⟩,ts)
  | _ => none

def storedCall (p : Header) : Reader Line
  | .word n::.dot::.word "exec"::.lp::.text s::.rp::.semi::
    .word "assert"::.dot::.word "sameValue"::.lp::.word "Array"::.dot::.word "isArray"::
    .lp::.word a::.rp::.comma::.word value::.rp::.semi::
    .word "assert"::.dot::.word "sameValue"::.lp::.word b::.dot::.word "length"::
    .comma::.decimal k::.rp::.semi::
    .word "assert"::.dot::.word "sameValue"::.lp::.word c::.lb::.decimal 0::.rb::
    .comma::.text v::.rp::.semi::ts => do
    guard (n = p.names.rx ∧ a = p.names.answer ∧ b = a ∧ c = a ∧ k ≤ 4294967295)
    return (.saved ⟨s,← boolean value,k,v⟩,ts)
  | _ => none

def observation (p : Header) : Reader Line
  | .word n::.dot::.word "lastIndex"::.comma::xs => do
    guard (n = p.names.rx)
    let (v,.rp::.semi::ts) ← operand p xs | none
    return (.cursor v,ts)
  | .word n::.comma::.word b::.rp::.semi::ts => do
    guard (n = p.flag)
    return (.flag (← boolean b),ts)
  | .word n::.dot::.word "exec"::.lp::.text s::.rp::.dot::.word "length"::
    .comma::.decimal k::.rp::.semi::ts => do
    guard (n = p.names.rx ∧ k ≤ 4294967295)
    return (.inline s k,ts)
  | _ => none

def line (p : Header) : Reader Line
  | .word "assert"::.dot::.word "sameValue"::.lp::ts => observation p ts
  | .word n::.dot::.word "lastIndex"::.gt::ts => do
    guard (n = p.names.rx)
    let (v,.semi::xs) ← operand p ts | none
    return (.assign v,xs)
  | .word n::.gt::ts =>
    if n = p.names.desc then probe p ts
    else if n = p.names.answer then storedCall p ts else none
  | _ => none

def lines (p : Header) : Nat → Tokens → Option (List Line)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (x,ts) ← line p ts
    return x::(← lines p n ts)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let (p,rest) ← header (ts.map Lex.Token.kind)
  let xs ← lines p 64 rest
  guard (!xs.isEmpty)
  return ⟨p,xs⟩

end JsProof.Test262.RegExpCursorStore
