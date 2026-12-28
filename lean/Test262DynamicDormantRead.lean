import Test262DynamicDormantRequest

/-!
The importer occurs only in uncalled function bodies. Function declarations, arrow initializers and bare async arrow expressions have distinct outer effects. A following call, a broken return or an illegal arrow cannot supply this evidence.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicDormant
open DynamicSyntax (Tokens)
open DynamicSyntax.Read (onLine arrow prelude semi endFile)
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
  body : Request
  deriving Repr

abbrev TailReader := Tokens → Option (Form × Request × Tokens)

def block (phase : Phase) (form : Form) (ts : Tokens) : Option (Form × Request × Tokens) := do
  let (expr,t) ← request phase ts
  return (form,expr,← take [.rc] (semi t))

def localArrow (phase : Phase) (ts : Tokens) : Option (Form × Request × Tokens) := do
  let t ← arrow (← take [.word "f",.eq,.lp,.rp] ts)
  if let ⟨.lc,_⟩ :: t := t then block phase .arrowBlock t
  else return (.arrowExpr,← request phase t)

def asyncArrow (phase : Phase) (ts : Tokens) : Option (Form × Request × Tokens) := do
  let t ← arrow (← take [.lp,.rp] (← onLine (← take [.word "async"] ts)))
  let (form,expr,t) ←
    if let ⟨.lc,_⟩ :: t := t then block phase .asyncArrowBlock (← take [.word "await"] t)
    else do
      -- Keep the closing parenthesis common to both arrow forms.
      let (expr,rest) ← request phase (← take [.word "await"] t)
      pure (.asyncArrowExpr,expr,rest)
  return (form,expr,← take [.rp] t)

def ordinary (phase : Phase) (ts : Tokens) : Option (Form × Request × Tokens) := do
  let t ← take [.word "fn",.lp,.rp,.lc] ts
  if let ⟨.word "return",_⟩ :: t := t then
    block phase .functionReturn (← onLine t)
  else block phase .functionBody t

def asynchronous (phase : Phase) (ts : Tokens) : Option (Form × Request × Tokens) := do
  let t ← take [.word "function"] (← onLine ts)
  if let ⟨.star,_⟩ :: t := t then
    return ← block phase .generatorAwait (← take [.word "f",.lp,.rp,.lc,.word "await"] t)
  let t ← take [.word "f",.lp,.rp,.lc] t
  match t with
  | ⟨.word "return",_⟩ :: t => block phase .asyncReturn (← take [.word "await"] (← onLine t))
  | ⟨.word "await",_⟩ :: t => block phase .asyncAwait t
  | t => block phase .asyncBody t

def closure (phase : Phase) : TailReader
  | ⟨.word "let",_⟩ :: t => localArrow phase t
  | ⟨.lp,_⟩ :: t => asyncArrow phase t
  | ⟨.word "function",_⟩ :: t => ordinary phase t
  | ⟨.word "async",_⟩ :: t => asynchronous phase t
  | _ => none

def parseWith (phase : Phase) (ts : Tokens) : Option Program := do
  let (duplicate,t) := prelude ts
  let (form,body,t) ← closure phase t
  guard (endFile t && decide (body.phase = phase))
  return ⟨duplicate,form,body⟩

theorem exact_phase {phase ts p}
    (ok : parseWith phase ts = some p) : p.body.phase = phase := by
  unfold parseWith at ok
  obtain ⟨⟨_,body,t⟩,_,rest⟩ := Objects.Assign.bind_some_iff.mp ok
  cases guardOk : endFile t && decide (body.phase = phase) with
  | false =>
    simp only [guardOk,guard,Bool.false_eq_true,ite_false] at rest
    cases rest
  | true =>
    simp only [guardOk,guard,ite_true] at rest
    cases rest
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp guardOk).2

abbrev parse := parseWith .evaluation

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
