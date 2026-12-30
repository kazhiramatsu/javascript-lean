import Test262SmStrictStatementForm

/-!
The reader does not guess an omitted statement terminator after a parenthesized expression. In the sole unwrapped nested declaration it explicitly removes the already-delimited final brace. A stripped brace ends a statement just like end of input.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictStatement
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open SmStrictSyntax (Shape Request Probe Decoded analyze mode prologue)

def emptyFunction (name : String) :=
  [Lexeme.word "function",.word name,.lp,.rp,.lc,.rc]

def core (name : String) (ts : Tokens) : Option (Kind × Tokens) :=
  match ts with
  | ⟨.lp,_⟩::t => do
    let t ← take (emptyFunction name ++ [.rp]) t
    pure (.expression,← finish t)
  | _ => do pure (.declaration,← take (emptyFunction name) ts)

def placed (p : Place) (name : String) (ts : Tokens)
    (a z : List Lexeme) : Option (Place × Kind) := do
  let (k,t) ← core name (← take a ts)
  let [] ← take z t | none
  pure (p,k)

def item (name : String) (ts : Tokens) : Option (Place × Kind) :=
  let inPlace := fun p a z => placed p name ts a z
  match ts with
  | ⟨.lc,_⟩::_ => inPlace .block [.lc] [.rc]
  | ⟨.word "if",_⟩::_ => inPlace .branch [.word "if",.lp,.word "true",.rp] []
  | ⟨.word "while",_⟩::_ => inPlace .whileLoop [.word "while",.lp,.word "true",.rp] []
  | ⟨.word "do",_⟩::_ => inPlace .doLoop [.word "do"] [.word "while",.lp,.word "true",.rp,.semi]
  | ⟨.word "for",_⟩::_::⟨.semi,_⟩::_ =>
    inPlace .forLoop [.word "for",.lp,.semi,.semi,.rp] []
  | ⟨.word "for",_⟩::_ =>
    inPlace .forIn [.word "for",.lp,.word "x",.word "in",.lb,.rb,.rp] []
  | ⟨.word "with",_⟩::_ => inPlace .withScope [.word "with",.lp,.word "o",.rp] []
  | ⟨.word "switch",_⟩::_ =>
    inPlace .switchCase [.word "switch",.lp,.number 1,.rp,.lc,.word "case",.number 1,.colon] [.rc]
  | ⟨.word "try",_⟩::_ => inPlace .tryBlock [.word "try",.lc]
    [.rc,.word "catch",.lp,.word "x",.rp,.lc,.rc]
  | ⟨.word "x",_⟩::_ => inPlace .label [.word "x",.colon] []
  | _ => inPlace .body [] []

def nested (s : Bool) (ts : Tokens) : Option Form := do
  let t ← take [.word "function",.word "f",.lp,.rp,.lc] ts
  let (own,t) := prologue t
  let ⟨.rc,_⟩::r := t.reverse | none
  let (p,k) ← item "g" r.reverse
  pure ⟨s,some own,p,k⟩

def shape : Shape Form := fun s ts =>
  match item "f" ts with
  | some (p,k) => some ⟨s,none,p,k⟩
  | none => nested s ts

end JsProof.Test262.SmStrictStatement
