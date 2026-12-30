import Test262ShadowEvalBoundary
import Test262TemplateValuesLex

/-!
Parse the cooked inner script separately from the caller. Expressions
whose evaluation would be observable during ToPrimitive can occur in
the object literal, but a non-callable result never enters a conversion.
Every supported direct-eval argument is also inspected as source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowEval
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ShadowBase (V num str fresh initial realm validate)
open ErrorIdentity (Target Kind)
open JsProof.Test262.Runtime (Tokens Lexeme Token)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean numberLit message)

abbrev lex := TemplateValues.lex
def quoted (ts : Tokens) : Option (Text × Tokens) := string ts <|> TemplateValues.Read.simple ts

def decode (s : Text) : Option Tokens := do
  guard (s.all fun n => n < 128)
  let input := s.map Char.ofNat
  TemplateValues.Scanner.scan (input.length+1) [] false input

def trim (s : Text) := s.dropWhile (fun n => n == 32 || n == 9 || n == 10 || n == 13)

def strictDirective (s : Text) : Bool :=
  (ascii "'use strict';").isPrefixOf (trim s) ||
    (ascii "\"use strict\";").isPrefixOf (trim s)

/-- A strict directive is recognized in the raw script, not just
by the decoded value of its string token. -/
def strictBody (ts : Tokens) : Option Body := do
  let t ← take [.str (ascii "use strict"),.semi] ts
  match t with
  | ⟨.word "eval",_⟩::⟨.lp,_⟩::⟨.str code,_⟩::⟨.rp,_⟩::⟨.semi,_⟩::[] =>
    let [] ← take [.word "var",.word "public",.eq,.number 1,.semi] (← decode code) | none
    return .abrupt (.nested true .publicWord)
  | ⟨.word "throw",_⟩::⟨.str _,false⟩::⟨.semi,_⟩::r =>
    if let some [] := take [.word "var",.word "public",.eq,.number 1,.semi] r then
      return .early .publicWord
    let [] ← take [.word "function",.word "lol",.lp,.rp,.lc,.word "arguments",.eq,
      .number 1,.semi,.rc] r | none
    return .early .arguments
  | _ => none

def thrown : Tokens → Option Body
  | [⟨.word "throw",_⟩,⟨.number 42,false⟩] => some (.abrupt .number)
  | ⟨.word "throw",_⟩::⟨.word "new",false⟩::⟨.word id,_⟩::⟨.lp,_⟩::t => do
    match id,t with
    | "ReferenceError",[⟨.str _,_⟩,⟨.rp,_⟩] => return .abrupt .reference
    | "TypeError",[⟨.str _,_⟩,⟨.rp,_⟩] => return .abrupt .typed
    | "Error",[⟨.rp,_⟩] => return .abrupt .error
    | _,_ => none
  | _ => none

def literal : Tokens → Option (Datum × Tokens)
  | ⟨.str s,_⟩::t => some (.text s,t)
  | ⟨.minus,_⟩::⟨.number 0,_⟩::t => some (.number Number.negZero,t)
  | ⟨.number n,_⟩::t => if n ≤ 1000 then some (.number (.ofNat n),t) else none
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | ⟨.word "null",_⟩::t => some (.null,t)
  | ⟨.word "true",_⟩::t => some (.flag true,t)
  | ⟨.word "false",_⟩::t => some (.flag false,t)
  | ⟨.word "NaN",_⟩::t => some (.number .nan,t)
  | _ => none

def returnText (ts : Tokens) : Option Tokens := do
  let ⟨.str _,false⟩::t ← take [.lp,.rp,.lc,.word "return"] ts | none
  take [.semi,.rc,.comma] t

def conversionObject (ts : Tokens) : Option Body := do
  let t ← returnText (← take [.lp,.lc,.lb,.word "Symbol",.dot,.word "toPrimitive",.rb] ts)
  let t ← returnText (← take [.word "toString"] t)
  let ⟨.number 1,false⟩::t ← take [.word "valueOf",.lp,.rp,.lc,.word "return"] t | none
  let [] ← take [.semi,.rc,.rc,.rp,.semi] t | none
  return .object .coercible

def simple (ts : Tokens) : Option Body := do
  if let [] := ts then return .empty
  if let some [] := take [.lc,.rc] ts then return .block
  if let some [] := take [.word "function",.word "fn",.lp,.rp,.lc,.rc] ts then
    return .declaration
  if let some [] := take [.word "..."] ts then return .early .ellipsis
  if let some [] := take [.word "eval",.lp,.str (ascii "..."),.rp,.semi] ts then
    return .abrupt (.nested false .ellipsis)
  if let some [] := take [.number 1,.plus,.number 1] ts then return .add
  if let some [] := take [.word "globalThis"] ts then return .object .global
  if let some [] := take [.lb,.rb] ts then return .object .array
  if let some [] := take [.word "Object",.dot,.word "create",.lp,.word "null",.rp] ts then
    return .object .bare
  let (d,[]) ← literal ts | none
  return .literal d

def inner (s : Text) : Option Body := do
  let ts ← decode s
  if strictDirective s then strictBody ts
  else simple ts <|> thrown ts <|> conversionObject ts

theorem strict_prefix (s : Text) (ok : strictDirective s = true) :
    inner s = (decode s).bind strictBody := by
  rw [inner,ok]
  cases decode s <;> rfl

theorem inspected (ok : inner s = some b) :
    ∃ ts, decode s = some ts ∧
      (if strictDirective s then strictBody ts
       else simple ts <|> thrown ts <|> conversionObject ts) = some b := by
  unfold inner at ok
  exact Assign.bind_some_iff.mp ok

end JsProof.Test262.ShadowEval
