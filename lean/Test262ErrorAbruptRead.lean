import Test262ErrorAbruptReceiver
import Test262GlobalPrimitiveRead

/-!
A template token can only be produced by the exact fixed diagnostic including its substitution. Preserve restricted line boundaries on the two arrows and throws. Consecutive assertions require a semicolon or a line terminator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorAbrupt
open JsProof.Values JsProof.Objects
open Objects.ErrorText (nameKey messageKey defaultName)
open Objects.Conversion (toStringKey valueOfKey)
open GlobalVisibility (ascii varKey)
open ErrorRender (ops text)
open ErrorFamily (Family)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GlobalVisibility (take)

def diagnose (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) := do
  if c = '`' then
    let rest ← Negative.Header.takeText "Error.prototype.toString.call(${String(v)})`" cs
    return (.symbol (.word "call!"),rest)
  Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    let (part,tail) ← diagnose line c cs
    let rest ← scan n part.after tail
    return part.emit line rest

def lex (s : String) : Result Tokens :=
  let input := bytes s
  match scan (input.length+1) false input with
  | none => reject "error-abrupt" "unsupported token"
  | some ts => .ok ts

inductive Program where
  | bare
  | each
  | calls (cs : List Check)
  deriving Repr, Lean.ToExpr

def stringify : List Lexeme :=
  [.word "Error",.dot,.word "prototype",.dot,.word "toString"]
def call : List Lexeme := stringify ++ [.dot,.word "call",.lp]
def overKeys : List Lexeme :=
  [.lb,.str (ascii "name"),.comma,.str (ascii "message"),.rb,.dot,.word "forEach",
   .lp,.word "function",.lp,.word "key",.rp,.lc,
   .word "Object",.dot,.word "defineProperty",.lp,.word "this",.comma,.word "key",.comma,
   .lc,.word "get",.colon,.word "function",.lp,.rp,.lc,.word "throw"]
def throws : List Lexeme := [.word "assert",.dot,.word "throws",.lp]

def bare (ts : Tokens) : Option Program := do
  let ⟨.word "new",false⟩::rest ← take overKeys ts | none
  let [] ← take ([.word "Test262Error",.lp,.word "key",.plus,
    .str (ascii " lookup should not be performed"),.rp,.semi,.rc,.comma,.rc,.rp,.semi,
    .rc,.comma,.word "this",.rp,.semi,.word "var",.word "toString",.eq] ++ stringify ++ [.semi] ++
    throws ++ [.word "TypeError",.comma,.word "function",.lp,.rp,.lc,.word "toString",.lp,.rp,
      .semi,.rc,.rp,.semi]) rest | none
  return .bare

def eachValue (ts : Tokens) : Option Program := do
  let ⟨.arrow,false⟩::rest ← take [.lb,.word "undefined",.comma,.word "null",.comma,.number 1,
    .comma,.word "true",.comma,.str (ascii "string"),.comma,.word "Symbol",.lp,.rp,.rb,.dot,
    .word "forEach",.lp,.lp,.word "v",.rp] ts | none
  let ⟨.arrow,false⟩::more ← take ([.lc] ++ throws ++ [.word "TypeError",.comma,.lp,.rp]) rest | none
  let [] ← take ([.lc] ++ call ++ [.word "v",.rp,.semi,.rc,.comma,.word "call!",.rp,.semi,.rc,
    .rp,.semi]) more | none
  return .each

def argument : Tokens → Option (Bad × Tokens)
  | ⟨.word "Symbol",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::rest => some (.symbol,rest)
  | ⟨.lc,_⟩::⟨.word x,_⟩::⟨.colon,_⟩::⟨.word "undefined",_⟩::⟨.comma,_⟩::
    ⟨.word y,_⟩::⟨.colon,_⟩::⟨.word "undefined",_⟩::⟨.rc,_⟩::rest =>
    if x = "toString" ∧ y = "valueOf" then some (.blocked false,rest)
    else if x = "valueOf" ∧ y = "toString" then some (.blocked true,rest)
    else none
  | _ => none

def operation : Tokens → Option (Request × Tokens)
  | ⟨.word ctor,_⟩::⟨.lp,_⟩::rest => do
    let f ← Family.read ctor
    let (v,tail) ← argument rest
    return (.convert (.constructor f) v,← take [.rp] tail)
  | ts => do
    let rest ← take (call ++ [.lc]) ts
    match rest with
    | ⟨.word "message",_⟩::⟨.colon,_⟩::more =>
      let (v,tail) ← argument more
      return (.convert .render v,← take [.rc,.rp] tail)
    | ⟨.word "get",_⟩::⟨.word k,_⟩::more =>
      let f ← match k with
        | "name" => some Field.name
        | "message" => some Field.message
        | _ => none
      let ⟨.word "new",false⟩::tail ← take [.lp,.rp,.lc,.word "throw"] more | none
      return (.getter f,← take [.word "Test262Error",.semi,.rc,.rc,.rp] tail)
    | _ => none

def statementEnd : Tokens → Option Tokens
  | [] => some []
  | ⟨.semi,_⟩::rest => some rest
  | ts@(⟨.word "assert",true⟩::_) => some ts
  | _ => none

def check (ts : Tokens) : Option (Check × Tokens) := do
  let ⟨.word tag,_⟩::rest ← take throws ts | none
  let expected ← match tag with
    | "Test262Error" => some true
    | "TypeError" => some false
    | _ => none
  let (r,tail) ← operation (← take [.comma,.word "function",.lp,.rp,.lc] rest)
  let endCall := match tail with
    | ⟨.semi,_⟩::more => more
    | _ => tail
  let (_,after) ← GlobalPrimitive.string (← take [.rc,.comma] endCall)
  return (⟨expected,r⟩,← statementEnd (← take [.rp] after))

def many : Nat → Tokens → Option (List Check)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (c,rest) ← check ts
    return c :: (← many n rest)

def parse (ts : Tokens) : Option Program :=
  match ts with
  | ⟨.lb,_⟩::⟨.str _,_⟩::_ => bare ts
  | ⟨.lb,_⟩::_ => eachValue ts
  | [] => none
  | _ => (many ts.length ts).map Program.calls

end JsProof.Test262.ErrorAbrupt
