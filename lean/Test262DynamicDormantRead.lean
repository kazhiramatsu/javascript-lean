import Test262DynamicImportRead

/-!
The importer occurs only in uncalled function bodies. Function declarations, arrow initializers and bare async arrow expressions have distinct outer effects. A following call, a broken return or an illegal arrow cannot supply this evidence.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicDormant
open DynamicSyntax (Tokens)
open DynamicSyntax.Read (request onLine arrow prelude semi endFile)
open ModuleAsync.Read (take)

inductive Form where
  | arrowExpr | arrowBlock
  | asyncArrowExpr | asyncArrowBlock
  | functionBody | functionReturn
  | asyncBody | asyncAwait | asyncReturn
  | generatorAwait
  deriving Repr

structure Program where
  duplicate : Bool
  form : Form
  body : DynamicSyntax.Expr
  deriving Repr

abbrev TailReader := Tokens → Option (Form × DynamicSyntax.Expr × Tokens)

def block (form : Form) (ts : Tokens) : Option (Form × DynamicSyntax.Expr × Tokens) := do
  let (expr,t) ← request ts
  return (form,expr,← take [.rc] (semi t))

def localArrow (ts : Tokens) : Option (Form × DynamicSyntax.Expr × Tokens) := do
  let t ← arrow (← take [.word "f",.eq,.lp,.rp] ts)
  if let ⟨.lc,_⟩ :: t := t then block .arrowBlock t
  else return (.arrowExpr,← request t)

def asyncArrow (ts : Tokens) : Option (Form × DynamicSyntax.Expr × Tokens) := do
  let t ← arrow (← take [.lp,.rp] (← onLine (← take [.word "async"] ts)))
  let (form,expr,t) ←
    if let ⟨.lc,_⟩ :: t := t then block .asyncArrowBlock (← take [.word "await"] t)
    else do
      -- Keep the closing parenthesis common to both arrow forms.
      let (expr,rest) ← request (← take [.word "await"] t)
      pure (.asyncArrowExpr,expr,rest)
  return (form,expr,← take [.rp] t)

def ordinary (ts : Tokens) : Option (Form × DynamicSyntax.Expr × Tokens) := do
  let t ← take [.word "fn",.lp,.rp,.lc] ts
  if let ⟨.word "return",_⟩ :: t := t then
    block .functionReturn (← onLine t)
  else block .functionBody t

def asynchronous (ts : Tokens) : Option (Form × DynamicSyntax.Expr × Tokens) := do
  let t ← take [.word "function"] (← onLine ts)
  if let ⟨.star,_⟩ :: t := t then
    return ← block .generatorAwait (← take [.word "f",.lp,.rp,.lc,.word "await"] t)
  let t ← take [.word "f",.lp,.rp,.lc] t
  match t with
  | ⟨.word "return",_⟩ :: t => block .asyncReturn (← take [.word "await"] (← onLine t))
  | ⟨.word "await",_⟩ :: t => block .asyncAwait t
  | t => block .asyncBody t

def closure : TailReader
  | ⟨.word "let",_⟩ :: t => localArrow t
  | ⟨.lp,_⟩ :: t => asyncArrow t
  | ⟨.word "function",_⟩ :: t => ordinary t
  | ⟨.word "async",_⟩ :: t => asynchronous t
  | _ => none

def parse (ts : Tokens) : Option Program := do
  let (duplicate,t) := prelude ts
  let (form,body,t) ← closure t
  guard (endFile t)
  return ⟨duplicate,form,body⟩

def decode (strict : Bool) (source : String) : Option Program := do
  parse (← DynamicSyntax.tokens strict source)

def Reads (strict : Bool) (source : String) (p : Program) : Prop :=
  ∃ ts, DynamicSyntax.tokens strict source = some ts ∧ parse ts = some p

theorem decoded {strict source p} (h : decode strict source = some p) : Reads strict source p :=
  Objects.Assign.bind_some_iff.mp h

theorem Reads.scanned {strict source p} (h : Reads strict source p) :
    ∃ ts, Runtime.Lex.Scanned true true (bytes source) ts ∧ parse ts = some p := by
  obtain ⟨ts,scan,read⟩ := h
  exact ⟨ts,DynamicSyntax.tokenized scan,read⟩

end JsProof.Test262.DynamicDormant
