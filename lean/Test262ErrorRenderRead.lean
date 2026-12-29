import Test262ErrorRenderRun
import Test262GlobalPrimitiveRead

/-!
Accept a complete Script. Match the literal receiver, method and comparison operands in every assertion, preserve construction versus a call, and consume the exact assignment to the inherited method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorRender
open JsProof.Values JsProof.Objects
open Objects.ErrorText (nameKey messageKey defaultName join)
open Objects.Conversion (toStringKey)
open GlobalVisibility (ascii varKey)
open JsProof.Test262.Runtime (Lexeme Tokens)
open GlobalVisibility (take)
open GlobalPrimitive (string message start)

def lex (source : String) : Result Tokens :=
  let input := bytes source
  match GlobalPrimitive.scan (input.length+1) false input with
  | some ts => .ok ts
  | none => reject "error-render" "unsupported token"

def readName : List Lexeme := [.word "errObj",.dot,.word "name"]
def showText : List Lexeme := [.dot,.word "toString",.lp,.rp]
def render : List Lexeme := [.word "errObj"] ++ showText

def messageArg : Tokens → Option (Option Text × Tokens)
  | ⟨.rp,_⟩::tail => some (none,tail)
  | ⟨.str s,_⟩::⟨.rp,_⟩::tail => some (some s,tail)
  | _ => none

def assign : Tokens → Option (Option Text × Tokens)
  | ⟨.word "errObj",_⟩::⟨.dot,_⟩::⟨.word "name",_⟩::⟨.eq,_⟩::⟨.str v,_⟩::⟨.semi,_⟩::rest =>
    some (some v,rest)
  | ts => some (none,ts)

def check (actual : List Lexeme) (ts : Tokens) : Option (Text × Tokens) := do
  let (expected,more) ← string (← GlobalPrimitive.cond actual ts)
  let ⟨.rp,_⟩::⟨.lc,_⟩::⟨.word "throw",_⟩::⟨.word "new",false⟩::⟨.word "Test262Error",_⟩::
      ⟨.lp,_⟩::⟨.str _,_⟩::⟨.plus,_⟩::tail := more | none
  return (expected,← take (actual ++ [.rp,.semi,.rc]) tail)

def named (ts : Tokens) : Option Program := do
  let inside ← take [.word "var",.word "errObj",.eq,.word "new",.word "Error",.lp] ts
  let (m,tail) ← messageArg inside
  let (n,rest) ← assign (← take [.semi] tail)
  match rest with
  | ⟨.word "if",_⟩::_ =>
    let (a,t) ← check readName rest
    let (v,[]) ← check render t | none
    return .instanceCall ⟨n,m⟩ (.nameAndText a v)
  | _ =>
    let (v,last) ← string (← start render rest)
    let [] ← message last | none
    return .instanceCall ⟨n,m⟩ (.same v)

def direct (ts : Tokens) : Option Program := do
  let inside ← take [.word "assert",.dot,.word "notSameValue",.lp,.word "new",.word "Error",.lp] ts
  let (m,rest) ← messageArg inside
  let last ← take (showText ++ [.comma,.word "undefined"]) rest
  let [] ← message last | none
  return .instanceCall ⟨none,m⟩ .defined

def input : Tokens → Option (Input × Tokens)
  | ⟨.rc,_⟩::rest => some (⟨none,none⟩,rest)
  | ⟨.word "message",_⟩::⟨.colon,_⟩::⟨.str m,_⟩::⟨.rc,_⟩::rest => some (⟨none,some m⟩,rest)
  | ⟨.word "name",_⟩::⟨.colon,_⟩::⟨.str n,_⟩::⟨.rc,_⟩::rest => some (⟨some n,none⟩,rest)
  | ⟨.word "name",_⟩::⟨.colon,_⟩::⟨.str n,_⟩::⟨.comma,_⟩::
    ⟨.word "message",_⟩::⟨.colon,_⟩::⟨.str m,_⟩::⟨.rc,_⟩::rest => some (⟨some n,some m⟩,rest)
  | _ => none

def method : List Lexeme := [.word "Error",.dot,.word "prototype",.dot,.word "toString"]

def generic : Nat → Tokens → Option (List Assertion)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let tail ← take ([.word "assert",.dot,.word "sameValue",.lp] ++ method ++
      [.dot,.word "call",.lp,.lc]) ts
    let (x,rest) ← input tail
    let (expect,last) ← string (← take [.rp,.comma] rest)
    let after ← take [.rp,.semi] last
    return ⟨x,expect⟩ :: (← generic n after)

def constructedText (construct : Bool) (ts : Tokens) : Option (Text × Tokens) := do
  let actual := (if construct then [Lexeme.word "new"] else []) ++
      [.word "Error",.lp,.rp] ++ showText
  let (answer,rest) ← string (← start actual ts)
  return (answer,← message rest)

def switching (construct : Bool) (ts : Tokens) : Option Program := do
  let (first,rest) ← constructedText construct ts
  let next ← take (method ++ [.eq,.word "Object",.dot,.word "prototype",.dot,.word "toString",.semi]) rest
  let (last,[]) ← constructedText construct next | none
  return .changeMethod construct first last

def prototype (ts : Tokens) : Option Program := do
  let rest ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "Error",.dot,.word "prototype",
    .comma,.word "Symbol",.dot,.word "toStringTag",.comma,.lc,.word "value",.colon,.word "null",
    .comma,.rc,.rp,.semi] ts
  let after ← start [.word "Object",.dot,.word "prototype",.dot,.word "toString",.dot,.word "call",
    .lp,.word "Error",.dot,.word "prototype",.rp] rest
  let (expected,[⟨.rp,_⟩,⟨.semi,_⟩]) ← string after | none
  return .prototype expected

def parse : Tokens → Option Program
  | ts@(⟨.word "var",_⟩::_) => named ts
  | ts@(⟨.word "Object",_⟩::_) => prototype ts
  | ts@(⟨.word "assert",_⟩::⟨.dot,_⟩::⟨.word "notSameValue",_⟩::_) => direct ts
  | ts@(⟨.word "assert",_⟩::_) =>
    switching true ts <|> switching false ts <|> (generic (ts.length+1) ts).map Program.generic
  | _ => none

end JsProof.Test262.ErrorRender
