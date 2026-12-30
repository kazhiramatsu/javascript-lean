import Test262SmGeneratorSyntaxGoal

/-!
Closed grammar for declaration and expression forms. Unsupported syntax fails recognition. A known-invalid placement is classified separately. Preserve the line break immediately before a potential delegation star.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmGeneratorSyntax
open Values (Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish numberToken textToken)
open GeneratorMeta (unpack repack)

-- Only the outer closing brace is removed. Tokens in a nested block,
-- getter, object literal or inner function remain in the body grammar.
def splitBody : Nat → Tokens → Option (Tokens × Tokens)
  | _,[] => none
  | n,t::ts => do
    if n == 0 && t.lexeme == .rc then return ([],ts)
    let next := match t.lexeme with | .lc => n+1 | .rc => n-1 | _ => n
    let (front,tail) ← splitBody next ts
    pure (t::front,tail)

def tightOperands : Tokens → Bool
  | [] => true
  | t::ts =>
    let ok := match t.lexeme,ts with
      | .word "yield",⟨.colon,_⟩::_ => true
      | .word "yield",⟨_,line⟩::_ | .word "return",⟨_,line⟩::_ => !line
      | _,_ => true
    ok && tightOperands ts

def allowedGenerator (gen : Bool) (u : Use) : Option Use :=
  if gen then some u else none

def recognize (gen : Bool) (ts : Tokens) : Option Use := do
  if let [⟨.word "yield",_⟩,⟨.star,line⟩,⟨.word "foo",_⟩] := ts then
    return ← allowedGenerator gen (.delegate line)
  guard (tightOperands ts)
  match ts.map Runtime.Token.lexeme with
  | [] => pure .empty
  | [.word "yield",.colon,.number _] => pure .label
  | [.word "yield",.colon,.word "yield",.lp,.word "yield",.plus,.word "yield",
     .lp,.number _,.rp,.rp,.semi] => pure .label
  | [.word "yield",.eq,.number _,.semi] => pure .assignment
  | [.word "var",.word "yield",.eq,.number _,.semi] => pure .variable
  | [.word "yield",.word "?",.word "yield",.colon,.word "yield"] =>
    allowedGenerator gen .conditional
  | [.word "yield",.number _,.plus,.word "yield",.number _,.semi] =>
    allowedGenerator gen .additive
  | [.word "function",.word "yield",.lp,.rp,.lc,.rc] =>
    pure (.nested .declaration false)
  | [.word "function",.star,.word "yield",.lp,.rp,.lc,.rc] =>
    pure (.nested .declaration true)
  | [.lp,.word "function",.word "yield",.lp,.rp,.lc,.rc,.rp,.semi] =>
    pure (.nested .expression false)
  | [.lp,.word "function",.star,.word "yield",.lp,.rp,.lc,.rc,.rp,.semi] =>
    pure (.nested .expression true)
  | [.word "function",.word "f",.lp,.word "yield",.rp,.lc,.word "yield",.lp,
      .word "yield",.plus,.word "yield",.lp,.number _,.rp,.rp,.semi,.rc] => pure .resetParameter
  | [.word "yield",.number _,.semi,.word "yield",.number _,.semi]
  | [.lp,.word "yield",.number _,.rp,.plus,.lp,.word "yield",.number _,.rp,.semi]
  | [.word "yield",.semi] | [.word "yield"]
  | [.lp,.word "yield",.rp] | [.lb,.word "yield",.rb] | [.lc,.word "yield",.rc]
  | [.lp,.word "yield",.rp,.comma,.lp,.word "yield",.rp]
  | [.word "yield",.semi,.word "yield"]
  | [.lp,.word "yield",.rp,.word "?",.word "yield",.colon,.word "yield"]
  | [.word "yield",.number _,.semi,.word "return",.semi]
  | [.word "yield",.number _,.semi,.word "return",.number _,.semi]
  | [.word "yield",.number _,.semi,.word "return",.number _,.semi,.word "yield",.str _,.semi]
  | [.word "yield",.number _,.semi]
  | [.word "yield",.word "yield",.number _,.semi]
  | [.word "yield",.number _,.plus,.lp,.word "yield",.number _,.rp,.semi]
  | [.word "yield",.lp,.lc,.word "yield",.colon,.number _,.rc,.rp]
  | [.word "yield",.lp,.lc,.word "get",.word "yield",.lp,.rp,.lc,.word "return",
      .number _,.semi,.rc,.rc,.rp]
  | [.word "yield",.word "obj",.dot,.word "yield",.semi]
  | [.word "yield",.lp,.number _,.rp,.semi] => allowedGenerator gen .yieldOK
  | _ => none

def functionForm (pos : Position) (ts : Tokens) : Option (Form × Tokens) := do
  let ts ← take [.word "function"] ts
  let (gen,ts) := match ts with
    | ⟨.star,_⟩::ts => (true,ts)
    | _ => (false,ts)
  let (named,ts) ← (match ts with
    | ⟨.word "yield",_⟩::ts => some (true,ts)
    | ⟨.word "f",_⟩::ts | ⟨.word "g",_⟩::ts => some (false,ts)
    | _ => if pos = .expression then some (false,ts) else none)
  let ts ← take [.lp] ts
  let (parameter,ts) := match ts with
    | ⟨.word "yield",_⟩::ts => (true,ts)
    | ⟨.word "obj",_⟩::ts => (false,ts)
    | _ => (false,ts)
  let ts ← take [.rp,.lc] ts
  let (strict,ts) := match take [directive,.semi] ts with
    | some tail => (true,tail)
    | none => (false,ts)
  let (body,tail) ← splitBody 0 ts
  let use ← recognize gen body
  pure (⟨gen,named,parameter,strict,use⟩,tail)

end JsProof.Test262.SmGeneratorSyntax
