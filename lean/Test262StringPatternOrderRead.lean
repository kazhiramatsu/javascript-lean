import Test262StringPatternOrderRun
import Test262StringSplitOrderTerms
import Test262StringPatternSyntax

/-! Scope the actual receiver, both operand references and the catch
binding. Restrict conversion names to ordinary string keys. The
callback form requires a trailing, unassigned var with the exact
free name used by both occurrences of the function expression. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.StringPatternOrder
open Objects
open TypedArrayBrands (Tokens Reader)
open StringPattern.Parser (safe restricted)
open StringSplitOrder (Entries)
open Values (Text)

abbrev lexAll := RegExpScan.lexAll

def ordinary (xs : Entries) :=
  xs.all fun e => e.1 == Conversion.toStringKey || e.1 == Conversion.valueOfKey

structure Scope where
  id : String
  value : Text
  boxed : Bool

def scope : Reader Scope
  | .word "var"::.word id::.gt::.text s::.semi::t => some (⟨id,s,false⟩,t)
  | .word "var"::.word id::.gt::.word "new"::.word "String"::.lp::.text s::.rp::.semi::t =>
    some (⟨id,s,true⟩,t)
  | _ => none

def target (used : List String) : Reader (Option Scope) := fun ts => do
  if let some (a,t) := scope ts then
    guard (safe a.id && !used.contains a.id)
    return (some a,t)
  return (none,ts)

def subject (a : Option Scope) : Reader (Text × Bool)
  | .text s::t => if a.isNone then some ((s,false),t) else none
  | .word id::t => do
    let some x := a | none
    guard (x.id == id)
    return ((x.value,x.boxed),t)
  | _ => none

def pair (q r : String) (xs ys : Entries) (ts : Tokens) : Option Program := do
  guard (ordinary xs && ordinary ys && safe q && safe r && q != r)
  let (a,.word "try"::.lc::.word "var"::.word dst::.gt::t) ← target [q,r] ts | none
  let ((s,box),.dot::.word "replace"::.lp::.word left::.comma::.word right::.rp::.semi::
      .word "throw"::.word "new"::.word "Test262Error"::.lp::.text _::.rp::.semi::t) ←
      subject a t | none
  guard (left == q && right == r)
  let [.rc,.word "catch",.lp,.word e,.rp,.lc,.word "if",.lp,.word test,.word "!==",
     .text expected,.rp,.lc,.word "throw",.word "new",.word "Test262Error",.lp,.text _,
     .sign false,.word showName,.rp,.semi,.rc,.rc] := t | none
  let used := [q,r] ++ (a.map Scope.id).toList
  guard (safe dst && safe e && !used.contains dst && !(dst::used).contains e &&
    e == test && e == showName)
  return ⟨⟨xs,.ordinary ys,s,box⟩,.caught expected⟩

def functionCall (a : Scope) (q : String) : Reader String
  | .word receiverName::.dot::.word "replace"::.lp::.word name::.comma::.word "function"::
      .lp::.rp::.lc::.word "return"::.word x::.semi::.rc::.rp::t => do
    guard (receiverName == a.id && name == q && x != a.id && x != q && safe x)
    return (x,t)
  | _ => none

def closure (q : String) (xs : Entries) (ts : Tokens) : Option Program := do
  guard (safe q && ordinary xs)
  let (some a,.word "if"::.lp::t) ← target [q] ts | none
  let (x,.word "!=="::.text expected::.rp::.lc::.word "throw"::.word "new"::
    .word "Test262Error"::.lp::.text _::.sign false::t) ← functionCall a q t | none
  let (y,[.rp,.semi,.rc,.word "var",.word z,.semi]) ← functionCall a q t | none
  guard (x == y && y == z)
  return ⟨⟨xs,.closure x,a.value,a.boxed⟩,.returned expected⟩

def parse (ts : Lex.Tokens) : Option Program := do
  guard (restricted ts)
  let (bs,t) ← StringSplitOrder.Parser.objects [] 2 (ts.map Lex.Token.kind)
  match bs with
  | [(q,xs),(r,ys)] => pair q r xs ys t
  | [(q,xs)] => closure q xs t
  | _ => none

end JsProof.Test262.StringPatternOrder
