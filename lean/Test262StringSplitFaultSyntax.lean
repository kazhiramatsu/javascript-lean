import Test262StringSplitFaultRun
import Test262TypedArrayConversionScan

/-! Closed declaration reader. Names are local to one Script.
No method body can capture another mutable binding. Check the
prototype override and every assignment before reading the call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.StringSplitFault
open TypedArrayBrands (Tokens Reader)
open StringPattern.Parser (safe restricted)
open Values (Text)

abbrev lexAll := TypedArrayConversionScan.lexAll

def distinct : List String → Bool
  | [] => true
  | name::xs => safe name && !xs.contains name && distinct xs

def declaration : Reader String
  | .word "function"::.word name::.lp::.word arg::.rp::.lc::.word "this"::.dot::
      .word "message"::.gt::.word id::.logical .orOp::.text []::.semi::.rc::
      .word c::.dot::.word "prototype"::.dot::.word "toString"::.gt::.word "function"::
      .lp::.rp::.lc::.word "return"::.text _::.sign false::.word "this"::.dot::
      .word "message"::.semi::.rc::.semi::t => do
    guard (distinct [name,arg] && id == arg && c == name)
    return (name,t)
  | _ => none

def property : Reader Field
  | .lb::.word "Symbol"::.dot::.word "toPrimitive"::.rb::t => some (.primitive,t)
  | .lb::.word "Symbol"::.dot::.word "split"::.rb::t => some (.splitter,t)
  | .dot::.word "toString"::t => some (.string,t)
  | .dot::.word "valueOf"::t => some (.number,t)
  | _ => none

def outcome (ctor : String) : Reader Body
  | .rc::.semi::t => some (.empty,t)
  | .word "throw"::.word "new"::.word name::.lp::tail => do
    let (msg,t) := match tail with
      | .text s::t => (some s,t)
      | t => (none,t)
    let .rp::.semi::.rc::.semi::rest := t | none
    if name == ctor then return (.custom msg,rest)
    guard (name = "Test262Error")
    return (.poison,rest)
  | _ => none

def assignments (ctor owner : String) : Nat → Reader Entries
  | 0,_ => none
  | n+1,t => do
    if let .word id::tail := t then
      if id == owner then
        let (f,.gt::.word "function"::.lp::.rp::.lc::u) ← property tail | none
        let (b,v) ← outcome ctor u
        let (more,w) ← assignments ctor owner n v
        return ((f,b)::more,w)
    return ([],t)

def object (ctor : String) : Reader (String × Entries)
  | .word "var"::.word name::.gt::.lc::.rc::.semi::t => do
    let (fs,u) ← assignments ctor name (t.length+1) t
    guard (!fs.isEmpty)
    return ((name,fs),u)
  | _ => none

def assertion (ctor : String) : Tokens → Option Tokens
  | .word "assert"::.dot::.word "throws"::.lp::.word name::.comma::.word "function"::
      .lp::.rp::.lc::t => if name == ctor then some t else none
  | _ => none

def close : Tokens → Bool
  | [.rp,.semi,.rc,.rp,.semi] | [.rp,.semi,.rc,.comma,.text _,.rp,.semi] => true
  | _ => false

end JsProof.Test262.StringSplitFault
