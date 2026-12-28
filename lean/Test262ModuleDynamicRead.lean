import Test262ModuleDynamicTerms

/-!
Only a checked call or next() may start a function body. A rejection
is caught either inside an ordinary async function or outside the
suspended invocation. Control statements must each reach the import once.
All admitted bindings are strict identifiers even in the sloppy Script run.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleDynamic
open Values

namespace Read

open ModuleAsync.Read (take name sameLine)

def ordinary (obj : Operand) (isArrow : Bool) (ts : Tokens) : Option (Program × Tokens) := do
  let (f,t) ← name ts
  guard (distinct obj f)
  let t ← if isArrow then arrow false t else take [.lp,.rp] t
  let (p,t) ← chain obj (.direct (.ordinary isArrow)) (← take [.lc] t)
  let t ← take [.rc] t
  let t ← if isArrow then endDecl t else pure t
  return (p,← take [.semi] (← caller f false t))

def outside (obj : Operand) (f : String) (generator returns block : Bool)
    (ts : Tokens) : Option (Program × Tokens) := do
  let (arg,t) ← obj.read (← take [.word "await"] ts)
  let t ← if block then take [.semi,.rc] t else pure t
  let t ← if generator then pure t else endDecl t
  let (a,t) ← handler (← caller f generator t)
  return (⟨.outside generator returns,arg,a⟩,t)

def asyncArrow (obj : Operand) (ts : Tokens) : Option (Program × Tokens) := do
  let (f,t) ← name ts
  guard (distinct obj f)
  let t ← arrow true t
  if let ⟨.lc,_⟩ :: t := t then
    let (returns,t) ← returned t
    outside obj f false returns true t
  else outside obj f false true false t

def asyncFunction (obj : Operand) (ts : Tokens) : Option (Program × Tokens) := do
  guard (sameLine ts)
  let t ← take [.word "function"] ts
  let (gen,t) := match t with
    | ⟨.star,_⟩ :: t => (true,t)
    | more => (false,more)
  let (f,t) ← name t
  guard (distinct obj f)
  let (ret,t) ← returned (← take [.lp,.rp,.lc] t)
  if gen then outside obj f true ret true t
  else
    let (waits,t) := match t with
      | ⟨.word "await",_⟩ :: more => (true,more)
      | more => (false,more)
    guard (waits || !ret)
    let (p,t) ← chain obj (.inside waits ret) t
    return (p,← take [.semi] (← caller f false (← take [.rc] t)))

def block (obj : Operand) (scope : Surround) (ts : Tokens) : Option (Program × Tokens) := do
  let (p,t) ← chain obj (.direct scope) (← take [.lc] ts)
  return (p,← take [.rc] t)

def counted (obj : Operand) (ts : Tokens) : Option (Program × Tokens) := do
  let (x,t) ← name ts
  guard (distinct obj x)
  let ⟨.number n,_⟩ :: t ← take [.eq] t | none
  let ⟨.increment,false⟩ :: t ← take [.semi,.word "while",.lp,.bang,.word x,.rp,.lc,.word x] t | none
  let (p,t) ← chain obj (.direct (.count n)) (← take [.semi] t)
  return (p,← take [.rc] t)

def entry (obj : Operand) : Reader Program
  | ⟨.word "function",_⟩ :: t => ordinary obj false t
  | ⟨.word "async",_⟩ :: t => asyncFunction obj t
  | ⟨.word "const",_⟩ :: t => asyncArrow obj t
  | ⟨.word "let",_⟩ :: t => ordinary obj true t <|> counted obj t
  | ⟨.word "if",_⟩ :: ⟨.lp,_⟩ :: t => do
    let (condition,t) ← boolean t
    let t ← take [.rp] t
    match t with
    | ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: ⟨.word "else",_⟩ :: t => block obj (.branch condition false) t
    | _ => block obj (.branch condition true) t
  | ⟨.word "do",_⟩ :: t => do
    let (p,t) ← block obj .immediate t
    let (test,t) ← boolean (← take [.word "while",.lp] t)
    return ({p with frame := .direct (.repeatOnce test)},← take [.rp,.semi] t)
  | ts@(⟨.lc,_⟩ :: _) => block obj (.block none) ts
  | ts@(⟨.word _,_⟩ :: ⟨.colon,_⟩ :: _) => do
    let (x,t) ← name ts
    block obj (.block (some x)) (← take [.colon] t)
  | t => chain obj (.direct .immediate) t

def parse (ts : Tokens) : Option Program := do
  let (obj,t) ← coerce ts
  let (p,t) ← entry ⟨obj.map Prod.fst,request obj⟩ t
  match t with
  | [] | [⟨.semi,_⟩] => return p
  | _ => none

end Read

def decode (g : Goal) (source : String) : Option Program := do
  Read.parse (← g.lex source)

def Reads (g : Goal) (source : String) (p : Program) :=
  ∃ ts, Runtime.Lex.Scanned g.annexB true (bytes source) ts ∧ Read.parse ts = some p

theorem decoded {g source p} (h : decode g source = some p) : Reads g source p := by
  obtain ⟨ts,scan,parse⟩ := Objects.Assign.bind_some_iff.mp h
  exact ⟨ts,Goal.scanned scan,parse⟩

theorem strict_lex (source) : decode (.script true) source = decode (.script false) source := by
  simp only [decode,Goal.lex,Runtime.tokenize_strict]

end JsProof.Test262.ModuleDynamic
