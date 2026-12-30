import Test262RegExpNewTargetRun
import Test262RegExpCartesian

/-! Parse the complete closed script. Both calls are concise
methods. The bound constructor target must be an ordinary empty
function, with null as its only bind argument. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpNewTarget
open Objects
open Values (Text)
open TypedArrayBrands (Reader Tokens)
open StringScripts (World State proto getter)
open RegExpIterator (globalId functionPrototype)
open StringMatchIterator (ctor)
open PrimitiveHome (key)
open RegExpTemplate (text)
open RegExpSymbolCall (binding)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (declare declared flagValue)
open RegExpRecompile (Machine runtime Parsed)
open BoxedBrand (link)
open RegExpSymbolCall (boolean)
abbrev lexAll := RegExpArrowScan.lexAll

structure Start where
  signal : String
  original : String
  optionName : String
  source : Text
  flags : Text
  before : Bool
  during : Bool

def prelude : Reader Start
  | .word "var"::.word signal::.gt::.word before::.semi::
    .word "var"::.word original::.gt::.word literal::.semi::
    .word "var"::.word options::.gt::.lc::.word "toString"::.lp::.rp::.lc::
    .word "assert"::.dot::.word "sameValue"::.lp::.word arg::.comma::.word during::.rp::.semi::
    .word "return"::.text flags::.semi::.rc::.rc::.semi::ts => do
    guard (arg = signal)
    let ['/',c,'/'] := bytes literal | none
    guard (RegExpLiveCursor.simple [c.toNat])
    guard ((RegExpRecompile.derive [c.toNat] flags).isSome)
    return (⟨signal,original,options,[c.toNat],flags,← boolean before,← boolean during⟩,ts)
  | _ => none

def args (a : Start) : Reader String
  | .word "var"::.word name::.gt::.word "Reflect"::.dot::.word "construct"::.lp::
    .word "RegExp"::.comma::.lb::.word re::.comma::.word options::.rb::.comma::
    .word "Object"::.dot::.word "defineProperty"::.lp::.word "function"::.lp::.rp::.lc::.rc::
    .dot::.word "bind"::.lp::.word "null"::.rp::.comma::.text k::.comma::ts => do
    guard (re = a.original ∧ options = a.optionName ∧ Key.string k = RegExpConstructor.protoKey)
    return (name,ts)
  | _ => none

def body (a : Start) : Reader Bool
  | .lc::.word "get"::.lp::.rp::.lc::.word assigned::.gt::.word value::.semi::
    .word "return"::.word "RegExp"::.dot::.word "prototype"::.semi::
    .rc::.rc::.rp::.rp::.semi::ts => do
    guard (assigned = a.signal)
    return (← boolean value,ts)
  | _ => none

def assertions (signal name : String) : Tokens → Option Bool
  | [.word "assert",.dot,.word "sameValue",.lp,.word "Object",.dot,.word "getPrototypeOf",.lp,
     .word result,.rp,.comma,.word "RegExp",.dot,.word "prototype",.rp,.semi,
     .word "assert",.dot,.word "sameValue",.lp,.word reference,.comma,.word after,.rp,.semi] => do
    guard (result = name ∧ reference = signal)
    boolean after
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let (a,ts) ← prelude (ts.map Lex.Token.kind)
  let (name,ts) ← args a ts
  let (value,ts) ← body a ts
  let finalValue ← assertions a.signal name ts
  let p : Program := ⟨a.signal,a.original,a.optionName,name,a.source,a.flags,
    a.before,value,a.during,finalValue⟩
  guard (RegExpCartesian.distinct ["Reflect","$262","Test262Error","Symbol"] p.names)
  return p

end JsProof.Test262.RegExpNewTarget
