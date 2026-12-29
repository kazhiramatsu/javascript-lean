import Test262ThisForwardRun
import Test262StringPairRead

/-!
Strict directives must be unescaped. Each optional wrapper must be called. A bound function must be invoked exactly once and a second argument to apply would require an additional list conversion. Restricted productions after return or throw preserve the original line break. All observed variables have a dedicated initializer or fail resolution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThisForward
open GeneratorMeta (key ascii num str flag unpack repack)
open DescriptorScripts (Store V)
open FunctionThis (initial target enter arrayArgs box global proto wrapperProto)
open Objects.ArrayCallback (BindsThis bindThis bindThis_iff)
open Values (Text)

open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken start)

abbrev Reader (A : Type) := Tokens → Option (A × Tokens)

def lex (body : String) : Result Tokens :=
  if (bytes body).contains '\\' then reject "this" "escaped directive"
  else StringPair.lex body

theorem unescaped (ok : lex body = .ok ts) :
    (bytes body).contains '\\' = false ∧ StringPair.lex body = .ok ts := by
  unfold lex at ok
  split at ok
  next => cases ok
  next no => exact ⟨Bool.eq_false_iff.mpr no,ok⟩

def directive : Reader Bool
  | ⟨.str value,_⟩::⟨.semi,_⟩::ts => do
    guard (value = ascii "use strict")
    pure (true,ts)
  | ts => some (false,ts)

def position : Reader Position
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | ⟨.word "null",_⟩::t => some (.null,t)
  | ⟨.word "this",_⟩::t => some (.self,t)
  | ⟨.word "global",_⟩::t => some (.alias,t)
  | ⟨.word "o",_⟩::t => some (.obj,t)
  | _ => none

def seed : Reader Seed
  | ⟨.word "var",_⟩::⟨.word "global",_⟩::t => do
    pure (.alias,← take [.eq,.word "this",.semi] t)
  | ⟨.word "var",_⟩::⟨.word "o",_⟩::t => do
    pure (.obj,← take [.eq,.lc,.rc,.semi] t)
  | ts => some (.empty,ts)

def predicate : Reader Return
  | ⟨.same,_⟩::t => do
    let (p,t) ← position t
    pure (.compare false p,t)
  | ⟨.word "!==",_⟩::t => do
    let (p,t) ← position t
    pure (.compare true p,t)
  | ts => some (.self,ts)

def endFunction : Tokens → Option Tokens
  | ⟨.semi,_⟩::⟨.rc,_⟩::t | ⟨.rc,_⟩::t => some t
  | _ => none

def targetBody : Reader (Bool × Return) := fun ts => do
  let (flag,t) ← directive (← take [.word "function",.word "f",.lp,.rp,.lc] ts)
  let (p,t) ← predicate (← take [.word "this"] (← start "return" t))
  pure ((flag,p),← take [.semi] (← endFunction t))

def method : Reader Method
  | ⟨.word "call",_⟩::t => some (.call,t)
  | ⟨.word "apply",_⟩::t => some (.apply,t)
  | ⟨.word "bind",_⟩::t => some (.bound,t)
  | _ => none

def single : Reader (Option Position)
  | ⟨.rp,_⟩::t => some (none,t)
  | ts => do
    let (p,t) ← position ts
    pure (some p,← take [.rp] t)

def invocation : Reader Request
  | ⟨.word "f",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::t => some (⟨.plain,none⟩,t)
  | ts => do
    let (m,t) ← method (← take [.word "f",.dot] ts)
    let (arg,t) ← single (← take [.lp] t)
    let t ← if m = .bound then take [.lp,.rp] t else some t
    pure (⟨m,arg⟩,t)

def wrapper : Reader (Bool × Request) := fun ts => do
  let (mode,t) ← directive (← take [.lp,.rp,.lc] ts)
  let (q,t) ← invocation (← start "return" t)
  pure ((mode,q),← endFunction t)

abbrev Caller := Site × Request

def holder : Reader (Option Caller)
  | ⟨.word "function",_⟩::⟨.word "foo",_⟩::t => do
    let ((mode,q),t) ← wrapper t
    pure (some (.declared mode,q),t)
  | ts => some (none,ts)

def callSite (held : Option Caller) : Reader Caller := fun ts => do
  match held with
  | some p => do pure (p,← take [.word "foo",.lp,.rp] ts)
  | none =>
    match ts with
    | ⟨.lp,_⟩::⟨.word "function",_⟩::t => do
      let ((mode,q),t) ← wrapper t
      pure ((.anonymous mode,q),← take [.rp,.lp,.rp] t)
    | _ => do
      let (q,t) ← invocation ts
      pure ((.script,q),t)

def grouped (held : Option Caller) : Reader Caller := fun ts => do
  if let some out := callSite held ts then return out
  let (site,t) ← callSite held (← take [.lp] ts)
  pure (site,← take [.rp] t)

def optionalMessage : Tokens → Tokens
  | ⟨.comma,_⟩::⟨.str _,_⟩::t => t
  | ts => ts

def finishIf (ts : Tokens) : Option Tokens := do
  let (_,t) ← textToken (← start "throw" (← take [.rp,.lc] ts))
  take [.semi,.rc] t

def observe (held : Option Caller) : Reader (Caller × Probe)
  | ⟨.word "assert",_⟩::⟨.lp,_⟩::t => do
    let (site,t) ← grouped held t
    pure ((site,.checkTrue),← take [.rp,.semi] (optionalMessage t))
  | ⟨.word "assert",_⟩::⟨.dot,_⟩::⟨.word "sameValue",_⟩::⟨.lp,_⟩::t => do
    let (site,t) ← grouped held t
    let (p,t) ← position (← take [.comma] t)
    pure ((site,.checkSame p),← take [.rp,.semi] (optionalMessage t))
  | ⟨.word "if",_⟩::⟨.lp,_⟩::⟨.bang,_⟩::t => do
    let (site,t) ← grouped held t
    pure ((site,.ifFalse),← finishIf t)
  | ⟨.word "if",_⟩::⟨.lp,_⟩::t => do
    let (site,t) ← grouped held t
    let (p,t) ← position (← take [.word "!=="] t)
    pure ((site,.ifDifferent p),← finishIf t)
  | _ => none

def readProgram : Reader Program := fun ts => do
  let (s,t) ← seed ts
  let ((mode,code),t) ← targetBody t
  let (declared,t) ← holder t
  let (((site,call),probe),t) ← observe declared t
  pure (⟨s,mode,code,site,call,probe⟩,t)

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

end JsProof.Test262.ThisForward
