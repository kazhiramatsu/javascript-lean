import Test262ErrorPrototypeRun
import Test262GlobalPrimitiveRead

/-!
Keep all identifiers, calls, comparison operands, helper arguments, catch guards, throw branches and tag assertions. Diagnostic strings and the body of an uncalled constant-string callback are immaterial, but still checked for valid syntax.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorPrototype
open JsProof.Values JsProof.Objects
open Objects.Conversion (toStringKey valueOfKey)
open GlobalVisibility (ascii varKey)
open ErrorRender (tags text ownsData create)
open ErrorFamily (Family)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean message start numberLit)

def lex (s : String) : Result Tokens :=
  let input := bytes s
  match GlobalPrimitive.scan (input.length+1) false input with
  | none => reject "error-prototype" "unsupported token"
  | some ts => .ok ts

def chain : List Lexeme := [.word "Error",.dot,.word "prototype"]
def equal (x : List Lexeme) := [.word "assert",.dot,.word "sameValue",.lp] ++ x ++ [.comma]
def member (name : String) : List Lexeme :=
  [.word "Error",.dot,.word name,.lp,.str (ascii "prototype"),.rp]
def test (x : List Lexeme) (ts : Tokens) : Option Tokens := do
  message (← take ([.word "assert",.lp] ++ x) ts)
def invoke (name : String) : List Lexeme := [.dot,.word name,.lp,.rp]
def objectProto : List Lexeme := [.word "Object",.dot,.word "prototype"]
def swap := chain ++ [.dot,.word "toString",.eq] ++ objectProto ++ [.dot,.word "toString",.semi]

def remove (ts : Tokens) : Option Program := do
  let rest ← take ([.word "var",.word "proto",.eq] ++ chain ++ [.semi,
    .word "verifyNotConfigurable",.lp,.word "Error",.comma,.str (ascii "prototype"),.rp,.semi,
    .word "try",.lc] ++ equal ([.word "delete"] ++ chain)) ts
  let (b,m) ← boolean rest
  let ⟨.word "e",false⟩::after ← take [.rp,.semi,.rc,.word "catch",.lp,.word "e",.rp,.lc,
    .word "if",.lp,.word "e",.word "instanceof",.word "Test262Error",.rp,.lc,.word "throw"] m | none
  let ⟨.word "new",false⟩::more ← take ([.semi,.rc,.word "assert",.lp,.word "e",.word "instanceof",
    .word "TypeError",.rp,.semi,.rc,.word "if",.lp] ++ chain ++
    [.word "!==",.word "proto",.rp,.lc,.word "throw"]) after | none
  let (_,last) ← string (← take [.word "Test262Error",.lp] more)
  let [] ← take ([.plus] ++ chain ++ [.rp,.semi,.rc]) last | none
  return .remove b

def assign (ts : Tokens) : Option Program := do
  let ⟨.str _,false⟩::rest ← take ([.word "assert",.lp] ++ member "hasOwnProperty" ++
    [.rp,.semi,.word "var",.word "__obj",.eq] ++ chain ++ [.semi,.word "verifyNotWritable",
    .lp,.word "Error",.comma,.str (ascii "prototype"),.comma,.word "null",.comma,.word "function",
    .lp,.rp,.lc,.word "return"]) ts | none
  let [] ← take ([.semi,.rc,.rp,.semi] ++ equal chain ++ [.word "__obj",.rp,.semi]) rest | none
  return .assign

def own (ts : Tokens) : Option Program := do
  let rest ← test (member "hasOwnProperty") ts
  if rest.isEmpty then return .own
  let t ← test (.bang :: member "propertyIsEnumerable") rest
  let ⟨.increment,false⟩::more ← take [.word "var",.word "cout",.eq,.number 0,.semi,
    .word "for",.lp,.word "var",.word "p",.word "in",.word "Error",.rp,.lc,
    .word "if",.lp,.word "p",.same,.str (ascii "prototype"),.rp,.lc,.word "cout"] t | none
  let (n,tail) ← numberLit (← take ([.semi,.rc,.rc] ++ equal [.word "cout"]) more)
  guard (n ≤ 9007199254740991)
  let [] ← message tail | none
  return .loop n

def parent (ts : Tokens) : Option Program := do
  let [] ← test (objectProto ++ [.dot,.word "isPrototypeOf",.lp] ++ chain ++ [.rp]) ts | none
  return .parent

def refuse (ts : Tokens) : Option Program := do
  let ⟨.arrow,false⟩::rest ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp] ts | none
  let ⟨.word "new",false⟩::more ← take ([.lc] ++ chain ++ [.lp,.rp,.semi,.word "throw"]) rest | none
  let [] ← take [.word "Test262Error",.lp,.rp,.semi,.rc,.rp,.semi] more | none
  return .invoke

def objectTag (ts : Tokens) : Option Program := do
  let (s,rest) ← string (← take (swap ++ [.word "var",.word "__tostr",.eq] ++ chain ++
    invoke "toString" ++ [.semi] ++ equal [.word "__tostr"]) ts)
  let [] ← message rest | none
  return .objectTag s

def ctorTag (ts : Tokens) : Option Program := do
  let t ← message (← take ([.word "var",.word "constr",.eq] ++ chain ++
    [.dot,.word "constructor",.semi,.word "var",.word "err",.eq,.word "new",.word "constr",
     .semi,.word "assert",.dot,.word "notSameValue",.lp,.word "err",.comma,.word "undefined"]) ts)
  let u ← message (← take (equal [.word "err",.dot,.word "constructor"] ++ [.word "Error"]) t)
  let v ← test (chain ++ [.dot,.word "isPrototypeOf",.lp,.word "err",.rp]) u
  let (s,w) ← string (← take (swap ++ equal (.word "err" :: invoke "toString")) v)
  let (r,x) ← string (← take (equal ([.word "err"] ++ invoke "valueOf" ++ invoke "toString")) (← message w))
  let [] ← message x | none
  return .ctor s r

def parse : Tokens → Option Program
  | ts@(⟨.word "var",_⟩::⟨.word "proto",_⟩::_) => remove ts
  | ts@(⟨.word "var",_⟩::_) => ctorTag ts
  | ts@(⟨.word "Error",_⟩::_) => objectTag ts
  | ts@(⟨.word "assert",_⟩::⟨.dot,_⟩::_) => refuse ts
  | ts@(⟨.word "assert",_⟩::⟨.lp,_⟩::⟨.word "Object",_⟩::_) => parent ts
  | ts => own ts <|> assign ts

end JsProof.Test262.ErrorPrototype
