import Test262ErrorCauseRun
import Test262GlobalPrimitiveRead

/-!
Consume the native constructor loop, all variable references and option object shapes. A value-only undefined assertion is distinct from a missing descriptor. Helper flags are compared only where the source requests them.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorCause
open JsProof.Values JsProof.Objects
open Objects.ErrorText (messageKey)
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorFamily (Family)
open ErrorIdentity (place Live Ready seed Target)
open ErrorRender (noGetters)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean)

def read (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  if c = '<' then some (.symbol (.word "<!"),cs) else Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    let (part,tail) ← read line c cs
    let rest ← scan n part.after tail
    return part.emit line rest

def lex (s : String) : Result Tokens :=
  let input := bytes s
  match scan (input.length+1) false input with
  | none => reject "error-cause" "unsupported token"
  | some ts => .ok ts

def key (x : String) : Lexeme := .str (ascii x)
def loop : List Lexeme :=
  [.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,.word "i",.word "<!",
   .word "nativeErrors",.dot,.word "length",.semi,.increment,.word "i",.rp,.lc,
   .word "var",.word "nativeError",.eq,.word "nativeErrors",.lb,.word "i",.rb,.semi]

def Group.call : Group → List Lexeme
  | .native => [.word "new",.word "nativeError",.lp,.word "message"]
  | .error => [.word "new",.word "Error",.lp,.word "message"]
  | .aggregate => [.word "new",.word "AggregateError",.lp,.word "errors",.comma,.word "message"]

def bind := [Lexeme.word "var",.word "error",.eq]
def verify := [Lexeme.word "verifyProperty",.lp]

def flags (name : String) (ts : Tokens) : Option (Bool × Tokens) := do
  boolean (← take [.word name,.colon] ts)

def omitted (g : Group) (ts : Tokens) : Option Tokens :=
  take (verify ++ g.call ++ [.rp,.comma,key "cause",.comma,.word "undefined",.rp,.semi]) ts

def explicitUndef (g : Group) (ts : Tokens) : Option Tokens :=
  take (verify ++ g.call ++ [.comma,.lc,.word "cause",.colon,.word "undefined",.rc,.rp,
    .comma,key "cause",.comma,.lc,.word "value",.colon,.word "undefined",.rc,.rp,.semi]) ts

def causeBody (g : Group) (m : Text) (ts : Tokens) : Option Program := do
  let (s,t) ← string (← take [.word "var",.word "cause",.eq,.lc,.word "message",.colon] ts)
  let (c,u) ← flags "configurable" (← take ([.rc,.semi] ++ bind ++ g.call ++
    [.comma,.lc,.word "cause",.rc,.rp,.semi] ++ verify ++
    [.word "error",.comma,key "cause",.comma,.lc]) t)
  let (e,v) ← flags "enumerable" (← take [.comma] u)
  let (w,x) ← flags "writable" (← take [.comma] v)
  let y ← take [.comma,.word "value",.colon,.word "cause",.comma,.rc,.rp,.semi] x
  let z ← explicitUndef g (← omitted g y)
  if g.nativeLoop then
    let [] ← take (verify ++ g.call ++ [.comma,.lc,.rc,.rp,.comma,key "cause",.comma,
      .word "undefined",.rp,.semi,.rc]) z | none
  else guard z.isEmpty
  return ⟨g,m,some s,⟨w,e,c⟩⟩

def nativeCheck (name : String) : List Lexeme :=
  [.word name,.lp,.word "error",.comma,key "message",.rp,.semi]

def messageBody (g : Group) (m : Text) (ts : Tokens) : Option Program := do
  let more ← take (bind ++ g.call ++ [.rp,.semi,.word "verifyEqualTo",.lp,.word "error",
    .comma,key "message",.comma,.word "message",.rp,.semi]) ts
  match g with
  | .native =>
    let [] ← take (nativeCheck "verifyNotEnumerable" ++ nativeCheck "verifyWritable" ++
      nativeCheck "verifyConfigurable" ++ [.rc]) more | none
    return ⟨g,m,none,⟨true,false,true⟩⟩
  | .error =>
    let (w,t) ← flags "writable" (← take (verify ++
      [.word "error",.comma,key "message",.comma,.lc]) more)
    let (e,u) ← flags "enumerable" (← take [.comma] t)
    let (c,v) ← flags "configurable" (← take [.comma] u)
    let [] ← take [.rc,.rp,.semi] v | none
    return ⟨g,m,none,⟨w,e,c⟩⟩
  | .aggregate => none

def readBody (g : Group) (ts : Tokens) : Option Program := do
  let (m,t) ← string (← take [.word "var",.word "message",.eq] ts)
  let rest ← take [.semi] t
  match rest with
  | ⟨.word "var",_⟩::⟨.word "cause",_⟩::_ => causeBody g m rest
  | _ => messageBody g m rest

def parse (ts : Tokens) : Option Program := do
  match ts with
  | ⟨.word "for",_⟩::_ => readBody .native (← take loop ts)
  | ⟨.word "var",_⟩::⟨.word "errors",_⟩::more =>
    readBody .aggregate (← take [.eq,.lb,.rb,.semi] more)
  | _ => readBody .error ts

end JsProof.Test262.ErrorCause
