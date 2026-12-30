import Test262RegExpCartesianRun

/-! Parse the complete nested loops and check every occurrence of
the receiver, the table, the index and the four bound strings. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 27000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpCartesian
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpExecFallback (Atom empty fill Filled filled)
open RegExpCursorStore (number)
open Iteration
abbrev lexAll := RegExpArrowScan.lexAll

def values : Nat → Reader (List Text)
  | _,.text x::.rb::xs | _,.text x::.comma::.rb::xs => some ([x],xs)
  | n+1,.text x::.comma::xs => do
    let (more,ts) ← values n xs
    return (x::more,ts)
  | _,_ => none

def axis : Reader Axis
  | .word "for"::.lp::.word "var"::.word k::.word "of"::.lb::ts => do
    let (xs,.rp::.lc::ts) ← values 15 ts | none
    return (⟨k,xs⟩,ts)
  | _ => none

def distinct : List String → List String → Bool
  | _,[] => true
  | used,n::ns => RegExpSymbolCall.fresh used n && distinct (n::used) ns

def getter (a b : Axis) : Reader String
  | .word "var"::.word name::.gt::.lc::.word "get"::.word "exec"::.lp::.rp::.lc::
    .word "return"::.word "function"::.lp::.rp::.lc::
    .word "return"::.lb::.word x::.comma::.word y::.rb::.semi::
    .rc::.semi::.rc::.rc::.semi::ts => do
    guard (a.name = x ∧ b.name = y)
    return (name,ts)
  | _ => none

def assertion (p : Program) : Tokens → Option Program
  | .word "assert"::.dot::.word "sameValue"::.lp::
     .word "RegExp"::.dot::.word "prototype"::.lb::.word "Symbol"::.dot::.word "replace"::.rb::
     .dot::.word "call"::.lp::.word r::.comma::.word x::.comma::.word y::.rp::.comma::
     .word a::.lb::.word i::.rb::.rp::.semi::.word j::.question::.semi::.rc::.rc::.rc::.rc::[] => do
    guard (r = p.receiver ∧ x = p.input.name ∧ y = p.replacement.name ∧ a = p.table ∧
      i = p.counter ∧ j = i)
    guard (distinct [] p.names)
    return p
  | _ => none

def program : Tokens → Option Program
  | .word "var"::.word tab::.gt::.lb::ts => do
    let (xs,.semi::.word "var"::.word i::.gt::.decimal 0::.semi::ts) ← values 127 ts | none
    let (a,ts) ← axis ts
    let (b,ts) ← axis ts
    let (c,ts) ← axis ts
    let (d,ts) ← axis ts
    let (r,ts) ← getter a b ts
    assertion ⟨tab,xs,i,a,b,c,d,r⟩ ts
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  program (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpCartesian
