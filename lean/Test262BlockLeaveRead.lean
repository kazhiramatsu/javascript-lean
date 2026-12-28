import Test262BlockLeaveProgram

/-!
The throw and break forms project one or two nested lexical declarations. The finally-only form requires a caller-side catch. Restricted productions preserve line terminator checks, including named jumps.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BlockLeave
open Values (Text Number)
open GeneratorMeta (V key ascii num str unpack repack)
open BlockBindings (Binder Literal Atom Expr Event Op Cmd Exit Exec run run_iff restore literal noneCmd sequence)
open AnnexProperty (allowed permit)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)

def lex := ClassicForLabel.lex

namespace Read

def before (v : Literal) : Cmd := .step (.init "x" (literal v))

def observe (helper : Bool) (v : Literal) : Cmd :=
  let check := Cmd.step (.check "x" v)
  if helper then .seq (.call noneCmd) check else check

def checkX : Reader Literal := fun ts => do
  let (v,t) ← BlockBindings.Read.value
    (← take [.word "assert",.dot,.word "sameValue",.lp,.word "x",.comma] ts)
  pure (v,← take [.rp,.semi] t)

def probe (helper : Bool) : Reader Cmd := fun ts => do
  let t ← if helper then take [.word "f",.lp,.rp,.semi] ts else pure ts
  let (v,t) ← checkX t
  pure (observe helper v,t)

def initX := take [.word "let",.word "x",.eq]

def declaration : Reader Literal := fun ts => do
  let (v,t) ← BlockBindings.Read.value (← initX ts)
  pure (v,← take [.semi] t)

def jump (cont : Bool) (label : String) (ts : Tokens) : Option Tokens := do
  let keyword := if cont then "continue" else "break"
  if label = "" then take [.word keyword,.semi] ts
  else take [.word label,.semi] (← AsyncFromSync.start keyword ts)

def terminal (raises : Bool) : Reader Cmd := fun ts => do
  if raises then do
    let (v,t) ← BlockBindings.Read.value (← AsyncFromSync.start "throw" ts)
    pure (.step (.raise v),← take [.semi,.rc] t)
  else do
    let t ← jump false "label" ts
    pure (.step (.jump false "label"),← take [.rc] t)

def layers (raises : Bool) : Reader Cmd := fun ts => do
  let (v,t) ← declaration (← take [.lc] ts)
  match t with
  | ⟨.lc,_⟩ :: rest => do
    let (z,t) ← declaration rest
    let (last,t) ← terminal raises t
    pure (localX (literal v) (localX (literal z) last),← take [.rc] t)
  | _ => do
    let (last,t) ← terminal raises t
    pure (localX (literal v) last,t)

def catchStart := take [.word "catch",.lp,.word "e",.rp,.lc]
def finallyProbe (helper : Bool) : Reader Cmd := fun ts => do
  let (test,t) ← probe helper (← take [.word "finally",.lc] ts)
  pure (.scope [] test,← take [.rc] t)

def tryBody (helper outer : Bool) : Reader Cmd := fun ts => do
  let (body,t) ← layers true (← take [.word "try"] ts)
  if outer then do
    let (last,t) ← finallyProbe helper t
    pure (.cleanup body last,t)
  else do
    let t ← catchStart t
    match t with
    | ⟨.rc,_⟩ :: t => do
      let (last,t) ← finallyProbe helper t
      pure (.cleanup (.handle "e" body (.scope [] noneCmd)) last,t)
    | t => do
      let (test,t) ← probe helper t
      pure (.handle "e" body (.scope [] test),← take [.rc] t)

def invocation : Reader Literal := fun ts => do
  let (v,t) ← BlockBindings.Read.value (← take [.rc,.rp,.lp] ts)
  pure (v,← take [.rp,.semi] t)

def through (helper outer : Bool) : Reader Program := fun ts => do
  let (body,t) ← tryBody helper outer ts
  let (v,t) ← invocation t
  let activated := localX (literal v) body
  if outer then do
    let t ← catchStart (← take [.rc] t)
    let control := Cmd.handle "e" (.scope [] activated) (.scope [] noneCmd)
    pure ({helper,before := control},← take [.rc] t)
  else pure ({helper,before := activated},t)

def labeled (helper : Bool) : Reader Program := fun ts => do
  let (body,t) ← layers false (← take [.word "label",.colon] ts)
  let (after,t) ← probe helper t
  let (v,t) ← invocation t
  let p : Program := {helper,locals := [⟨"x",false⟩],before := before v,middle := .jump false "label" body,after}
  pure (p,t)

end Read

end JsProof.Test262.BlockLeave
