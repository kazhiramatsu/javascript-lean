import Test262ThisCreatedRun
import Test262ForInScopeLex

/-!
All constructor references are resolved by the syntactic form of the initializer. The two named reads construct independently. The guarded and notSameValue tests each inspect both actual operands. Local directives are unescaped and a restricted return cannot cross a line terminator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThisCreated
open GeneratorMeta (key ascii num str flag unpack repack)
open DescriptorScripts (Store V typeofValue)
open FunctionThis (initial)
open ThisForward (dispatch root Frame)
open Values (Text)
open ThisNest (Form Closure)

open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take start textToken)
open ThisForward (Reader directive optionalMessage finishIf)
open ThisNest (named close body)

def lex (body : String) : Result Tokens :=
  if (bytes body).contains '\\' then reject "thisCreated" "escaped directive"
  else ForInScope.lex body

def sibling (name : String) : Reader Bool := fun ts => do
  let (force,t) ← directive (← take [.word "function",.word name,.lp,.rp,.lc] ts)
  pure (force,← take [.word "typeof",.lp,.word "this",.rp,.semi,.rc] (← start "return" t))

def extra : Reader Bool
  | ⟨.word "function",_⟩::t => do
    pure (true,← take [.word "foobar",.lp,.rp,.lc,.rc] t)
  | t => some (false,t)

def argumentAt : Reader Argument
  | ⟨.number 1,_⟩::t => some (.one,t)
  | ⟨.str s,_⟩::t => do guard (s = ascii "1"); pure (.text,t)
  | ⟨.word "true",_⟩::t => some (.truth,t)
  | ⟨.word "undefined",_⟩::t => some (.undefinedValue,t)
  | ⟨.word "foobar",_⟩::t => some (.reference,t)
  | ⟨.rp,line⟩::t => some (.omitted,⟨.rp,line⟩::t)
  | _ => none

def observe (name : String) (force : Bool) : Reader Check := fun ts => do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let (x,t) ← argumentAt (← take [.word name,.dot,.word "call",.lp] t)
  let (s,t) ← textToken (← take [.rp,.comma] t)
  pure (⟨force,x,s⟩,← take [.rp,.semi] (optionalMessage t))

def typed : Reader Program := fun ts => do
  let (foo,t) ← sibling "foo" ts
  let (bar,t) ← sibling "bar" t
  let (present,t) ← extra t
  let (a,t) ← observe "foo" foo t
  let (b,t) ← observe "bar" bar t
  pure (.typed present a b,t)

def setup : Reader Closure
  | ⟨.word "var",_⟩::⟨.word "obj",_⟩::t => do
    let (c,t) ← body .immediate (← take [.eq,.word "new",.lp,.word "function"] t)
    pure (c,← take [.word "this",.semi,.rc,.rp,.semi] (← start "return" t))
  | ts => do
    let (c,t) ← named "f" ts
    pure (c,← close c (← take [.word "this",.semi] (← start "return" t)))

def value (hold : Bool) : Tokens → Option Tokens :=
  if hold then take [.word "obj"]
  else take [.lp,.word "new",.word "f",.lp,.rp,.rp]

def notSame := take [.word "assert",.dot,.word "notSameValue",.lp]

def asserted (hold : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.comma,.word "this"] (← value hold (← notSame ts))
  let t ← notSame (← take [.rp,.semi] (optionalMessage t))
  let t ← if hold then take [.lp,.word "typeof",.word "obj",.rp] t
    else do value false (← take [.word "typeof"] t)
  let t ← take [.comma,.str (ascii "undefined")] t
  take [.rp,.semi] (optionalMessage t)

def created : Reader Program := fun ts => do
  let (c,t) ← setup ts
  let hold := held c.form
  match t with
  | ⟨.word "if",_⟩::t => do
    let t ← value hold (← take [.lp,.lp] t)
    let t ← take [.same,.word "this",.rp,.word "||",.lp,.word "typeof"] t
    let t ← take [.same,.str (ascii "undefined"),.rp] (← value hold t)
    pure (.made c true,← finishIf t)
  | _ => do pure (.made c false,← asserted hold t)

def readProgram : Reader Program
  | ⟨.word "function",l⟩::⟨.word "foo",m⟩::ts =>
    typed (⟨.word "function",l⟩::⟨.word "foo",m⟩::ts)
  | ts => created ts

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

end JsProof.Test262.ThisCreated
