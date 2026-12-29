import Test262ErrorIdentityCases
import Test262GlobalPrimitiveRead

/-!
The three extra tokens can only be consumed when followed by the closing parenthesis of a single-argument check. The encoded arguments distinguish zero signs, infinities, bigint syntax and omitted values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorIdentity
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (tags text ownsData)
open ErrorFamily (Family)
open JsProof.Test262.Runtime (Tokens Lexeme Token)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean message start)

def read (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '0','n'::rest => some (.symbol (.word "0n!"),rest)
  | '4','2'::'n'::rest => some (.symbol (.word "42n!"),rest)
  | '/','a'::'/'::'g'::rest => some (.symbol (.word "/a/g!"),rest)
  | _,_ => GlobalPrimitive.read line c cs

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
  | none => reject "error-identity" "unsupported token"
  | some ts => .ok ts

inductive Profile where
  | base | ctor | cross | dynamic
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Program where
  | checks (profile : Profile) (tests : List Check)
  | fake (expected : Bool)
  | ctor (expected : Bool)
  | named (s : Text)
  deriving Repr, Lean.ToExpr

def Program.profile : Program → Profile
  | .checks p _ => p
  | .ctor _ => .ctor
  | _ => .base

def fn : List Lexeme := [.word "Error",.dot,.word "isError"]
def beginCall : List Lexeme :=
  [.word "assert",.dot,.word "sameValue",.lp] ++ fn ++ [.lp]

def ending (ts : Tokens) : Option (Bool × Tokens) := do
  let (b,rest) ← boolean (← take [.rp,.comma] ts)
  return (b,← take [.rp,.semi] rest)

def ctor (ts : Tokens) : Option Program := do
  let (s,t) ← boolean (← start ([.word "isConstructor",.lp] ++ fn ++ [.rp]) ts)
  let [] ← take ([.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.word "function",
    .lp,.rp,.lc,.word "new"] ++ fn ++ [.lp,.rp,.semi,.rc,.rp,.semi]) (← message t) | none
  return .ctor s

def named (ts : Tokens) : Option Program := do
  let (name,tail) ← string (← start (fn ++ [.dot,.word "name"]) ts)
  let [] ← take [.rp,.semi] tail | none
  return .named name

def fake (ts : Tokens) : Option Program := do
  let (b,[]) ← ending (← take ([.word "var",.word "fakeError",.eq,.lc,
    .word "__proto__",.colon,.word "Error",.dot,.word "prototype",.comma,
    .word "constructor",.colon,.word "Error",.comma,.word "message",.colon,.str [],.comma,
    .word "stack",.colon,.word "new",.word "Error",.lp,.rp,.dot,.word "stack",.rc,.semi,
    .word "if",.lp,.word "typeof",.word "Symbol",.same,.str (ascii "function"),.both,
    .word "typeof",.word "Symbol",.dot,.word "toStringTag",.same,.str (ascii "symbol"),
    .rp,.lc,.word "fakeError",.lb,.word "Symbol",.dot,.word "toStringTag",.rb,.eq,
    .str (ascii "Error"),.semi,.rc] ++ beginCall ++ [.word "fakeError"]) ts) | none
  return .fake b

def literal : Tokens → Option (Subject × Tokens)
  | ts@(⟨.rp,_⟩::_) => some (.missing,ts)
  | ⟨.word "undefined",_⟩::rest => some (.primitive .undef,rest)
  | ⟨.word "null",_⟩::rest => some (.primitive .null,rest)
  | ⟨.word "true",_⟩::rest => some (.primitive (.flag true),rest)
  | ⟨.word "false",_⟩::rest => some (.primitive (.flag false),rest)
  | ⟨.word "Infinity",_⟩::rest => some (.primitive (.number .posInfinity),rest)
  | ⟨.minus,_⟩::⟨.word "Infinity",_⟩::rest => some (.primitive (.number .negInfinity),rest)
  | ⟨.word "NaN",_⟩::rest => some (.primitive (.number .nan),rest)
  | ⟨.number n,_⟩::rest => some (.primitive (.number (.ofNat n)),rest)
  | ⟨.minus,_⟩::⟨.number 0,_⟩::rest => some (.primitive (.number .negZero),rest)
  | ⟨.str s,_⟩::rest => some (.primitive (.text s),rest)
  | ⟨.word "0n!",_⟩::rest => some (.bigInt 0 false,rest)
  | ⟨.word "42n!",_⟩::rest => some (.bigInt 42 false,rest)
  | ⟨.word "BigInt",_⟩::⟨.lp,_⟩::⟨.number n,_⟩::⟨.rp,_⟩::rest => some (.bigInt n true,rest)
  | ⟨.word "Symbol",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::rest => some (.symbol,rest)
  | _ => none

def primitiveChecks : Nat → Tokens → Option (List Check)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← literal (← take beginCall ts)
    let (b,u) ← ending t
    return ⟨x,b⟩ :: (← primitiveChecks n u)

end JsProof.Test262.ErrorIdentity
