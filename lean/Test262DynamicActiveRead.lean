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

abbrev Statement (α : Type) := Tokens → Option (Form × α × Tokens)

variable {α : Type}

def boolean : Reader Bool
  | ⟨.word "true",_⟩ :: t => some (true,t)
  | ⟨.word "false",_⟩ :: t => some (false,t)
  | _ => none

def expression (read : Reader α) (f : Form) (ts : Tokens) : Option (Form × α × Tokens) := do
  return (f,← read ts)

def braces (read : Reader α) (f : Form) (ts : Tokens) : Option (Form × α × Tokens) := do
  let (body,t) ← read (← take [.lc] ts)
  return (f,body,← take [.rc] (semi t))

def branch (read : Reader α) (test positive : Bool) : Statement α
  | ts@(⟨.lc,_⟩ :: _) => braces read (.branch test positive true) ts
  | ts => expression read (.branch test positive false) ts

def condition (read : Reader α) (ts : Tokens) : Option (Form × α × Tokens) := do
  let (test,t) ← boolean (← take [.lp] ts)
  let t ← take [.rp] t
  if let some more := take [.lc,.rc,.word "else"] t then branch read test false more
  else branch read test true t

def counted (read : Reader α) (ts : Tokens) : Option (Form × α × Tokens) := do
  let ⟨.number start,_⟩ :: t ← take [.word "x",.eq] ts | none
  let ⟨.increment,false⟩ :: t ← take [.semi,.word "while",.lp,.bang,.word "x",.rp,
    .lc,.word "x"] t | none
  let (expr,t) ← read (← take [.semi] t)
  return (.count start,expr,← take [.rc] (semi t))

def iteration (read : Reader α) (ts : Tokens) : Option (Form × α × Tokens) := do
  let (_,expr,t) ← braces read .immediate ts
  let (test,t) ← boolean (← take [.word "while",.lp] t)
  return (.repeatOnce test,expr,← take [.rp,.semi] t)

def comparison (name : String) (ts : Tokens) : Option (Target × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word name,.comma,.word "Promise"] ts
  if let some more := take [.dot,.word "prototype",.dot,.word "then"] t then
    return (.thenMethod,← take [.rp,.semi] more)
  return (.promise,← take [.rp,.semi] t)

def withScope (read : Reader α) (ts : Tokens) : Option (Form × α × Tokens) := do
  let t ← take [.lp] ts
  if let some more := take [.lc,.rc,.rp] t then return ← braces read .withPlain more
  let (expr,t) ← read t
  let (method,t) ← comparison "then" (← take [.rp,.lc] t)
  let (ctor,t) ← comparison "constructor" t
  return (.withRequest method ctor,expr,← take [.rc] t)

def statement (read : Reader α) : Statement α
  | ts@(⟨.lc,_⟩ :: _) => braces read (.block false) ts
  | ⟨.word "label",_⟩ :: ⟨.colon,_⟩ :: t => braces read (.block true) t
  | ⟨.word "do",_⟩ :: t => iteration read t
  | ⟨.word "if",_⟩ :: t => condition read t
  | ⟨.word "let",_⟩ :: t => counted read t
  | ⟨.word "with",_⟩ :: t => withScope read t
  | t => expression read .immediate t

def parse (ts : Tokens) : Option Program := do
  let (duplicate,t) := prelude ts
  let (form,expr,t) ← statement request t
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
