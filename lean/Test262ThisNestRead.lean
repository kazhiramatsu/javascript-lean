import Test262ThisNestRun

/-!
Read every declaration and invocation including the two independent directive prologues. A var-initialized function expression requires a terminating semicolon or a permitted ASI boundary. A declaration has no such requirement. The global case binds global to Script this before creating the outer function expression or calling the declared function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThisNest
open GeneratorMeta (key ascii num str flag unpack repack)
open DescriptorScripts (Store V typeofValue)
open FunctionThis (initial)
open ThisForward (dispatch root Frame)

open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish)
open ThisForward (Reader directive optionalMessage finishIf)

abbrev lex := ThisForward.lex

def absent := take [.str (ascii "undefined")]
def same := take [.word "assert",.dot,.word "sameValue",.lp]

def startNamed (name : String) : Reader Form
  | ⟨.word "function",_⟩::t => do pure (.declaration,← take [.word name] t)
  | ⟨.word "var",_⟩::t => do pure (.assigned,← take [.word name,.eq,.word "function"] t)
  | _ => none

def body (form : Form) : Reader Closure := fun ts => do
  let (mode,t) ← directive (← take [.lp,.rp,.lc] ts)
  pure (⟨form,mode⟩,t)

def named (name : String) : Reader Closure := fun ts => do
  let (form,t) ← startNamed name ts
  body form t

def immediate : Reader Closure := fun ts => do
  body .immediate (← take [.lp,.word "function"] ts)

def close (closure : Closure) (ts : Tokens) : Option Tokens := do
  let t ← take [.rc] ts
  match closure.form with
  | .immediate => take [.rp,.lp,.rp] t
  | .assigned => finish t
  | .declaration => some t

def typeBody (f : Closure) (ts : Tokens) : Option Tokens := do
  close f (← take [.word "typeof",.word "this",.semi] (← start "return" ts))

def definition (ts : Tokens) : Option (Option Closure × Tokens) := do
  if let some (f,t) := named "f" ts then
    return (some f,← typeBody f t)
  pure (none,ts)

def call (prior : Option Closure) : Reader Closure := fun ts => do
  match prior with
  | none => do
    let (f,t) ← immediate ts
    pure (f,← typeBody f t)
  | some f => do pure (f,← take [.word "f",.lp,.rp] ts)

def assertInner (prior : Option Closure) : Reader Closure := fun ts => do
  let (f,t) ← call prior (← same ts)
  let t ← absent (← take [.comma] t)
  pure (f,← take [.rp,.semi] (optionalMessage t))

def single : Reader Program := fun ts => do
  let (prior,t) ← definition ts
  match t with
  | ⟨.word "if",_⟩::⟨.lp,_⟩::rest => do
    let (f,t) ← call prior rest
    let t ← absent (← take [.word "!=="] t)
    pure (.single f true,← finishIf t)
  | _ => do
    let (f,t) ← assertInner prior t
    pure (.single f false,t)

def alias : Tokens → Option (Predicate × Tokens)
  | ⟨.word "var",_⟩::⟨.word "global",_⟩::t => do
    pure (.isGlobal,← take [.eq,.word "this",.semi] t)
  | ts => some (.typeIsUndefined,ts)

def second : Predicate → Tokens → Option Tokens
  | .typeIsUndefined => fun ts => do
    take [.rp] (← absent (← take [.lp,.lp,.word "typeof",.word "this",.rp,.same] ts))
  | .isGlobal => take [.lp,.word "this",.same,.word "global",.rp]

def assertion (p : Predicate) (ts : Tokens) : Option Tokens := do
  let t ← same ts
  let t ← match p with
    | .typeIsUndefined => do absent (← take [.word "typeof",.word "this",.comma] t)
    | .isGlobal => take [.word "this",.comma,.word "global"] t
  take [.rp,.semi] (optionalMessage t)

def andReturn (outer : Closure) (p : Predicate) : Reader Closure := fun ts => do
  let (prior,t) ← definition ts
  let (inner,t) ← call prior (← take [.lp] (← start "return" t))
  let t ← absent (← take [.same] t)
  let t ← second p (← take [.rp,.both] t)
  pure (inner,← close outer (← take [.semi] t))

def two (p : Predicate) : Reader Program := fun ts => do
  let (outer,t) ← immediate ts
  let (prior,t) ← definition t
  let (inner,t) ← assertInner prior t
  let t ← close outer (← assertion p t)
  pure (.nested outer inner p .assertions,← take [.semi] t)

def viaGuard (p : Predicate) : Reader Program := fun ts => do
  let (outer,t) ← immediate (← take [.word "if",.lp,.bang,.lp] ts)
  let (inner,t) ← andReturn outer p t
  pure (.nested outer inner p .guarded,← finishIf (← take [.rp] t))

def viaName (p : Predicate) : Reader Program := fun ts => do
  let (outer,t) ← named "f1" ts
  let (inner,t) ← andReturn outer p t
  match t with
  | ⟨.word "if",_⟩::rest => do
    let t ← take [.lp,.bang,.word "f1",.lp,.rp] rest
    pure (.nested outer inner p .guarded,← finishIf t)
  | _ => do
    let t ← take [.word "assert",.lp,.word "f1",.lp,.rp] t
    pure (.nested outer inner p .combined,← take [.rp,.semi] (optionalMessage t))

def readProgram : Reader Program := fun ts => do
  if let some result := single ts then return result
  let (p,t) ← alias ts
  match t with
  | ⟨.lp,_⟩::_ => two p t
  | ⟨.word "if",_⟩::_ => viaGuard p t
  | _ => viaName p t

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

end JsProof.Test262.ThisNest
