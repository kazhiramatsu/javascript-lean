import Test262StringReplaceThisRun

/-! The raw spelling matters in a Directive Prologue. Refuse escapes
before tokenization, including an escaped space inside use strict. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplaceThis
open TypedArrayBrands (Tokens Reader)
open StringPattern.Parser (literal restricted safe)
open Values (Text)

def plain (s : String) : Bool := (bytes s).all (fun c => c != '\\')

def lexCut (a b s : String) :=
  if plain s then RegExpScan.lexCut a b s else reject "syntax" "unexpected escape"

def lexAll (s : String) :=
  let (a,b) := ArrayScan.chunks s
  lexCut a b s

def directive : Tokens → Bool × Tokens
  | .text s::.semi::more => if s == (bytes "use strict").map Char.toNat then (true,more) else (false,[])
  | t => (false,t)

def decision (name : String) : Tokens → Option Tokens
  | .word "if"::.lp::.word "this"::.equal true false::.word id::.rp::.lc::t =>
      if id == name then some t else none
  | _ => none

def failure (allowThis : Bool) : Tokens → Option Tokens
  | .word "throw"::.word "new"::.word "Test262Error"::.lp::.text _::.rp::.semi::.rc::t =>
      some t
  | .word "throw"::.word "new"::.word "Test262Error"::.lp::.text _::.sign false::.text _::
      .sign false::.word "this"::.rp::.semi::.rc::t => if allowThis then some t else none
  | _ => none

def code (name : String) (ts : Tokens) : Option (Body × Tokens) := do
  let (strict,t) := directive ts
  let t ← decision name t
  if let .word "return"::.text x::.semi::.rc::.word "else"::.lc::.word "return"::.text y::
      .semi::.rc::xs := t then return (⟨strict,.choose x y⟩,xs)
  let .word "if"::.lp::.word "this"::.word "!=="::.word "undefined"::.rp::.lc::t ← failure false t
    | none
  let .word "return"::.text x::.semi::xs ← failure true t | none
  return (⟨strict,.requireUndefined x⟩,xs)

end JsProof.Test262.StringReplaceThis
