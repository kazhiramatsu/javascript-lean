import Test262EvalCells

/-!
A single function activation closes over a let binding or a top-level var. A named function expression has a separate name environment outside its body. The return token must share a line with the referenced name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallCapture
open Values (Text)
open GeneratorMeta (V key ascii num unpack repack)
open Objects.Compound
open AsyncFromSync (take textToken)
open FunctionNew.Read (Reader)
open EvalCells (Scope Store root top readValue read_iff_value)

def text (s : Text) : V := .primitive (.text s)
def lex := AsyncFromSync.lexAll
abbrev Tokens := Runtime.Tokens

inductive Declaration where
  | lexical (s : Text)
  | variable (s : Option Text)
  deriving Repr, DecidableEq, Lean.ToExpr

def Declaration.value : Declaration → V
  | .lexical x | .variable (some x) => text x
  | .variable none => .undef

def Declaration.lexicalSlot : Declaration → Bool
  | .lexical _ => true
  | .variable _ => false

inductive Expected where
  | undef | string (s : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

def Expected.value : Expected → V
  | .undef => .undef
  | .string s => text s

structure Program where
  named : Bool
  outer : Text
  inner : Declaration
  first : Expected
  second : Expected
  deriving Repr, DecidableEq, Lean.ToExpr

namespace Read

def assign : Reader Text := fun ts => do
  let (x,t) ← textToken (← take [.eq] ts)
  pure (x,← take [.semi] t)

def declaration (name : String) : Reader Declaration
  | ⟨.word "let",_⟩::ts => do
    let (x,t) ← assign (← take [.word name] ts)
    pure (.lexical x,t)
  | ⟨.word "var",_⟩::ts => do
    let t ← take [.word name] ts
    match t with
    | ⟨.semi,_⟩::t => pure (.variable none,t)
    | _ =>
      let (x,t) ← assign t
      pure (.variable (some x),t)
  | _ => none

def probe (name reads : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word name,.eq,.word "function",.lp,.rp,.lc,.word "return"] ts
  take [.word reads,.semi,.rc,.semi] (← AsyncFromSync.tight t)

def same (name : String) (call : Bool) : Reader Expected := fun t => do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word name] t
  let t ← if call then take [.lp,.rp] t else pure t
  let t ← take [.comma] t
  match t with
  | ⟨.word "undefined",_⟩::t => pure (.undef,← take [.rp,.semi] t)
  | ⟨.str s,_⟩::t => pure (.string s,← take [.rp,.semi] t)
  | _ => none

def closed : Reader Program := fun t => do
  let t ← take [.word "var",.word "probe",.semi,.lp,.word "function",.lp,.rp,.lc] t
  let (body,t) ← declaration "x" t
  let t ← probe "probe" "x" t
  let (outer,t) ← assign (← take [.rc,.lp,.rp,.rp,.semi,.word "var",.word "x"] t)
  let (x,t) ← same "probe" true t
  let (y,t) ← same "x" false t
  pure (⟨false,outer,body,x,y⟩,t)

def named : Reader Program := fun t => do
  let (outer,t) ← assign (← take [.word "var",.word "n"] t)
  let t ← probe "probeBefore" "n" (← take [.word "var"] t)
  let (probeName,t) ← match t with
    | ⟨.word "var",_⟩::⟨.word "probeInside",_⟩::t => pure ("probeInside",t)
    | ⟨.word "var",_⟩::⟨.word "probeBody",_⟩::t => pure ("probeBody",t)
    | _ => none
  let t ← take [.semi,.word "var",.word "func",.eq,.word "function",.word "n",.lp,.rp,.lc] t
  let (body,t) ← declaration "n" t
  guard (probeName = (if body.lexicalSlot then "probeInside" else "probeBody"))
  let t ← probe probeName "n" t
  let t ← take [.rc,.semi,.word "func",.lp,.rp,.semi] t
  let (x,t) ← same "probeBefore" true t
  let (y,t) ← same probeName true t
  pure (⟨true,outer,body,x,y⟩,t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.closed ts <|> Read.named ts | none
  pure p

end JsProof.Test262.CallCapture
