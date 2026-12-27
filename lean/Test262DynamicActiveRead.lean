import Test262DynamicActiveSyntax

/-!
The source of each comparison determines its actual expectation. The count-loop recognizer checks the update operand and the absence of a line terminator before ++. The only accepted variable for the counter is x, distinct from the optional prelude binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicActive.Read
open DynamicSyntax (Tokens Reader)
open DynamicSyntax.Read (request semi endFile prelude)
open ModuleAsync.Read (take)

abbrev Statement := Tokens → Option (Form × DynamicSyntax.Expr × Tokens)

def boolean : Reader Bool
  | ⟨.word "true",_⟩ :: t => some (true,t)
  | ⟨.word "false",_⟩ :: t => some (false,t)
  | _ => none

def expression (f : Form) (ts : Tokens) : Option (Form × DynamicSyntax.Expr × Tokens) := do
  return (f,← request ts)

def braces (f : Form) (ts : Tokens) : Option (Form × DynamicSyntax.Expr × Tokens) := do
  let (body,t) ← request (← take [.lc] ts)
  return (f,body,← take [.rc] (semi t))

def branch (test positive : Bool) : Statement
  | ts@(⟨.lc,_⟩ :: _) => braces (.branch test positive true) ts
  | ts => expression (.branch test positive false) ts

def condition (ts : Tokens) : Option (Form × DynamicSyntax.Expr × Tokens) := do
  let (test,t) ← boolean (← take [.lp] ts)
  let t ← take [.rp] t
  if let some more := take [.lc,.rc,.word "else"] t then branch test false more
  else branch test true t

def counted (ts : Tokens) : Option (Form × DynamicSyntax.Expr × Tokens) := do
  let ⟨.number start,_⟩ :: t ← take [.word "x",.eq] ts | none
  let ⟨.increment,false⟩ :: t ← take [.semi,.word "while",.lp,.bang,.word "x",.rp,
    .lc,.word "x"] t | none
  let (expr,t) ← request (← take [.semi] t)
  return (.count start,expr,← take [.rc] (semi t))

def iteration (ts : Tokens) : Option (Form × DynamicSyntax.Expr × Tokens) := do
  let (_,expr,t) ← braces .immediate ts
  let (test,t) ← boolean (← take [.word "while",.lp] t)
  return (.repeatOnce test,expr,← take [.rp,.semi] t)

def comparison (name : String) (ts : Tokens) : Option (Target × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word name,.comma,.word "Promise"] ts
  if let some more := take [.dot,.word "prototype",.dot,.word "then"] t then
    return (.thenMethod,← take [.rp,.semi] more)
  return (.promise,← take [.rp,.semi] t)

def withScope (ts : Tokens) : Option (Form × DynamicSyntax.Expr × Tokens) := do
  let t ← take [.lp] ts
  if let some more := take [.lc,.rc,.rp] t then return ← braces .withPlain more
  let (expr,t) ← request t
  let (method,t) ← comparison "then" (← take [.rp,.lc] t)
  let (ctor,t) ← comparison "constructor" t
  return (.withRequest method ctor,expr,← take [.rc] t)

def statement : Statement
  | ts@(⟨.lc,_⟩ :: _) => braces (.block false) ts
  | ⟨.word "label",_⟩ :: ⟨.colon,_⟩ :: t => braces (.block true) t
  | ⟨.word "do",_⟩ :: t => iteration t
  | ⟨.word "if",_⟩ :: t => condition t
  | ⟨.word "let",_⟩ :: t => counted t
  | ⟨.word "with",_⟩ :: t => withScope t
  | t => expression .immediate t

def parse (ts : Tokens) : Option Program := do
  let (duplicate,t) := prelude ts
  let (form,expr,t) ← statement t
  guard (endFile t)
  return ⟨duplicate,form,expr⟩

def decode (source : String) : Option Program := do
  parse (← DynamicSyntax.tokens false source)

def Reads (strict : Bool) (source : String) (p : Program) : Prop :=
  ∃ ts, Runtime.Lex.Scanned true true (bytes source) ts ∧
    DynamicSyntax.tokens strict source = some ts ∧ parse ts = some p

theorem decoded {source p} (strict : Bool) (h : decode source = some p) :
    Reads strict source p := by
  obtain ⟨ts,scan,read⟩ := Objects.Assign.bind_some_iff.mp h
  exact ⟨ts,DynamicSyntax.tokenized scan,(DynamicSyntax.same_tokens strict source).trans scan,read⟩

end JsProof.Test262.DynamicActive.Read
