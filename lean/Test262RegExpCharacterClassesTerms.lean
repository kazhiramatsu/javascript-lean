import Test262RegExpCharacterClassesRun
import Test262StringPatternSyntax

/-! Closed buildString literals and the six case-sensitive class
escapes. A repetition is nonempty and anchored at both ends.
The declaration group has one spelling in each mode. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

namespace JsProof.Test262.RegExpCharacterClasses
open Objects EscapedClasses
open Values (Text)
open RegExpFold (Alphabet)
open JsProof.RegExp.Property (Block text)

open TypedArrayBrands (Reader Tokens)

def points : Reader (List Nat)
  | .rb::t => some ([],t)
  | .decimal n::.rb::t => some ([n],t)
  | .decimal n::.comma::t => do
    let (ns,u) ← points t
    return (n::ns,u)
  | _ => none

def spans : Reader Spans
  | .rb::t => some ([],t)
  | .lb::.decimal lo::.comma::.decimal hi::.rb::.rb::t => some ([(lo,hi)],t)
  | .lb::.decimal lo::.comma::.decimal hi::.rb::.comma::t => do
    let (rs,u) ← spans t
    return ((lo,hi)::rs,u)
  | _ => none

def build : Reader (String × Block)
  | .word "const"::.word name::.gt::.word "buildString"::.lp::.lc::
    .word "loneCodePoints"::.colon::.lb::t => do
    let (xs,.comma::.word "ranges"::.colon::.lb::u) ← points t | none
    let (rs,.rc::.rp::.semi::v) ← spans u | none
    return ((name,⟨xs,rs⟩),v)
  | _ => none

def escape : Char → Option Escape
  | 'd' => some ⟨.digit,false⟩
  | 'D' => some ⟨.digit,true⟩
  | 's' => some ⟨.space,false⟩
  | 'S' => some ⟨.space,true⟩
  | 'w' => some ⟨.word,false⟩
  | 'W' => some ⟨.word,true⟩
  | _ => none

def pattern (s : String) : Option (Escape × Bool) :=
  match bytes s with
  | ['/','\\',x,'/'] => (escape x).map (fun e => (e,false))
  | ['/','^','\\',x,'+','$','/'] => (escape x).map (fun e => (e,true))
  | _ => none

def unique : List String → Bool
  | [] => true
  | name::names => StringPattern.Parser.safe name && name != "buildString" &&
    !names.contains name && unique names

def declaration : Reader (String × String)
  | .word "const"::.word n::.gt::.word s::.semi::t => some ((n,s),t)
  | _ => none

def declarations : Reader (List String × Escape × Bool)
  | ts => do
    let ((a,first),u) ← declaration ts
    let ((b,second),v) ← declaration u
    let ((c,third),t) ← declaration v
    let (e,positive) ← pattern first
    guard (second == first ++ "u" && third == first ++ "v")
    let .word "const"::.word all::.gt::.lb::.word x::.comma::.word y::.comma::.word z::
      .rb::.semi::.word "const"::.word errors::.gt::.lb::.rb::.semi::rest := t | none
    guard (a == x && b == y && c == z)
    return (([all,errors,a,b,c],e,positive),rest)

end JsProof.Test262.RegExpCharacterClasses
