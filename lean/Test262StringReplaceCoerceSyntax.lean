import Test262StringPatternSyntax
import Test262StringReplaceCoerceRun

/-! Names in the Script are fresh and pairwise distinct. A function
returned by the converter has simple distinct formals and a closed
body referencing the second formal. It is never invoked. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplaceCoerce
open TypedArrayBrands (Tokens Reader)
open StringPattern.Parser (literal restricted safe)
open StringRoundMV.Parser (unsigned)

abbrev lexAll := RegExpScan.lexAll

def distinct : List String → Bool
  | [] => true
  | id::xs => safe id && !xs.contains id && distinct xs

def lineBeforeTry : Lex.Tokens → Bool
  | [] => true
  | a::ts =>
    let next := ts.head?
    let missing := next.any (fun b => match a.kind,b.kind with
      | .rc,.word "try" => !b.line
      | _,_ => false)
    !missing && lineBeforeTry ts

def field : Tokens → Option (String × Tokens)
  | .word "var"::.word name::.gt::.lc::.word "toString"::.colon::.word "function"::
      .lp::.rp::.lc::.word "return"::t => some (name,t)
  | _ => none

def endMember : Tokens → Option Tokens
  | .semi::.rc::.rc::t | .rc::.rc::t => some t
  | _ => none

def assigned (owner : String) : Tokens → Option Tokens
  | .word id::.dot::.word "prototype"::.dot::.word "replace"::.gt::.word "String"::.dot::
      .word "prototype"::.dot::.word "replace"::.semi::t =>
    if id == owner then some t else none
  | _ => none

def wrapper (owner : String) : Tokens → Option (String × RoundMV.Literal × Tokens)
  | .word "var"::.word v::.gt::.word "new"::.word ctor::.lp::t => do
    guard (ctor = owner)
    let (l,.rp::.semi::u) ← unsigned false t | none
    return (v,l,← assigned owner u)
  | _ => none

def returned : Tokens → Option Tokens
  | .word "function"::.lp::.word a::.comma::.word b::.comma::.word c::.rp::.lc::
      .word "return"::.word ref::.sign false::.text _::t => do
    guard (distinct [a,b,c] && ref == b)
    -- ASI permits an omitted semicolon immediately before the body closes.
    let u ← match t with
      | .semi::.rc::rest | .rc::rest => endMember rest
      | _ => none
    return match u with
    | .semi::rest => rest
    | xs => xs
  | _ => none

structure FrameSyntax where
  self : String
  search : String
  item : Option String
  input : RoundMV.Literal
  pat : RegExpSyntax.Literal

def setup (ts : Tokens) : Option (FrameSyntax × Tokens) := do
  if let some (name,.word raw::xs) := field ts then
    let .semi::tail ← endMember xs | none
    let (self,l,t) ← wrapper "Object" tail
    return (⟨self,name,none,l,← literal raw⟩,t)
  let .word "var"::.word name::.gt::.word raw::.semi::t := ts | none
  let (self,l,t) ← wrapper "Number" t
  let (item,u) ← field t
  return (⟨self,name,some item,l,← literal raw⟩,← returned u)

end JsProof.Test262.StringReplaceCoerce
