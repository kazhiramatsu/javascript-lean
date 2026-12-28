import Test262ArrowCaptureRun

/-!
Read every declaration, callback, initializer, branch and query. A line
terminator may follow the arrow. It may not precede the arrow, split a
postfix update or separate return from its intended expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowCapture
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open FunctionReturn (Env fetch initializeNames)
open GeneratorMeta (fn flag hidden)
open Objects.ArrayCallback (bindThis)

abbrev lex := ForInGuard.lex

namespace Read
open ArrowBindings.Read (many assertion)
abbrev arrowToken := ArrowShape.Read.arrow
open ForInGuard (ne)

def under (t : Tokens) := do arrowToken (← take [.word "_"] t)

def returned (what : List Lexeme) (t : Tokens) := do
  take (what ++ [Lexeme.semi]) (← AsyncFromSync.start "return" t)

def numberResult : Reader Nat := fun t => do
  let (n,t) ← numberToken (← take [.comma] t)
  pure (n,← take [.rp,.semi] t)

def zeroBinding (x : String) (t : Tokens) := take [.word "var",.word x,.eq,.number 0,.semi] t
def declaration (x : String) (t : Tokens) :=
  take [.word "function",.word x,.lp,.rp,.lc] t
def usurper (t : Tokens) := take [.word "var",.word "usurper",.eq,.lc,.rc,.semi] t
def newF (t : Tokens) := take [.word "new",.word "F",.lp,.rp,.semi] t

def increment (x : String) : Tokens → Option Tokens
  | ⟨.word y,_⟩::⟨.increment,false⟩::⟨.semi,_⟩::t => if x = y then some t else none
  | _ => none

def counter (x : String) : Reader Nat := fun ts => do
  numberResult (← take [.word x] (← assertion ts))

def each : Reader Program := fun t => do
  let t ← usurper (← zeroBinding "calls" t)
  let (n,t) ← numberToken (← take [.lb] t)
  let t ← take [.rb,.dot,.word "forEach",.lp,.word "value"] t
  let t ← increment "calls" (← take [.lc] (← arrowToken t))
  let t ← take [.word "assert",.dot,.word "notSameValue",.lp,.word "this",.comma,
    .word "usurper",.rp,.semi,.rc,.comma,.word "usurper",.rp,.semi] t
  let (expected,t) ← counter "calls" t
  pure (.each n expected,t)

def alias : Reader Program := fun t => do
  let t ← declaration "f" t
  let t ← take [.word "var",.word "args",.eq,.word "arguments",.semi,
    .word "var",.word "af",.eq] t
  let t ← returned [.word "arguments"] (← take [.lc] (← under t))
  let t ← returned [.word "args",.same,.word "af",.lp,.rp] (← take [.rc,.semi] t)
  let t ← take [.rc,.word "assert",.lp,.word "f",.lp,.rp,.rp,.semi] t
  pure (.arguments,t)

def shadow : Reader Program := fun t => do
  let t ← AsyncFromSync.start "return" (← declaration "f" t)
  let t ← arrowToken (← take [.lp,.word "arguments",.rp] t)
  let t ← assertion (← take [.word "arguments",.semi,.rc] t)
  let (x,t) ← numberToken (← take [.word "f",.lp] t)
  let (y,t) ← numberToken (← take [.rp,.lp] t)
  let (e,t) ← numberResult (← take [.rp] t)
  pure (.shadow x y e,t)

def target : List Lexeme := [.word "new",.dot,.word "target"]

def immediate : Reader Program := fun t => do
  let total := "functionInvocationCount"
  let builds := "newInvocationCount"
  let t ← declaration "F" (← zeroBinding builds (← zeroBinding total t))
  let t ← under (← take [.word "if",.lp,.lp] t)
  let t ← take (target ++ [Lexeme.rp,.lp,.rp,ne,.word "undefined",.rp,.lc]) t
  let t ← increment total (← take [.rc] (← increment builds t))
  let t ← newF (← take [.rc,.word "F",.lp,.rp,.semi] t)
  let (x,t) ← counter total t
  let (y,t) ← counter builds t
  pure (.immediate x y,t)

def assigned (t : Tokens) := do
  let t ← take [.word "this",.dot,.word "af",.eq] (← declaration "F" t)
  take [.lc] (← under t)

def instantiate (t : Tokens) := do newF (← take [.word "var",.word "f",.eq] t)
def select (t : Tokens) := do take [.word "f",.dot,.word "af"] (← assertion t)

def numeric : Reader Nat := fun t => do
  let (n,t) ← numberToken (← AsyncFromSync.start "return" t)
  pure (n,← take [.semi] t)

def stored : Reader Program := fun t => do
  let t ← take ([Lexeme.word "if",.lp] ++ target ++ [Lexeme.rp,.lc]) (← assigned t)
  let (yes,t) ← numeric t
  let (no,t) ← numeric (← take [.rc] t)
  let t ← instantiate (← take [.rc,.semi,.rc] t)
  let (e,t) ← numberResult (← take [.lp,.rp] (← select t))
  pure (.stored yes no e,t)

def dispatch : Reader Dispatch := fun ts => do
  let t ← select ts
  let (way,t) ← match t with
    | ⟨.lp,_⟩::⟨.rp,_⟩::t => some (Dispatch.method,t)
    | ⟨.dot,_⟩::⟨.word method,_⟩::t => do
      let t ← take [.lp,.word "usurper",.rp] t
      match method with
      | "apply" => pure (.apply,t)
      | "call" => pure (.call,t)
      | "bind" => pure (.bind,← take [.lp,.rp] t)
      | _ => none
    | _ => none
  pure (way,← take [.comma,.word "f",.rp,.semi] t)

def receivers : Reader Program := fun t => do
  let t ← returned [.word "this"] (← assigned t)
  let t ← instantiate (← usurper (← take [.rc,.semi,.rc] t))
  let (ways,t) ← many dispatch (t.length+1) t
  guard (!ways.isEmpty)
  pure (.receivers ways,t)

def script (ts : Tokens) :=
  each ts <|> alias ts <|> shadow ts <|> immediate ts <|> stored ts <|> receivers ts
end Read

def grammar := Read.script

end JsProof.Test262.ArrowCapture
