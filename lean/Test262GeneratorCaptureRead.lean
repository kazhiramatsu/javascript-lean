import Test262GeneratorCaptureBindings

/-!
Read each outer, parameter and body closure at its own source
position. Assertions and setter calls are consumed in program order.
Calling a setter directly or passing it to assert.throws gives distinct
expectations. The parser never infers strictness from an assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorCapture
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open KeyedTable.Read (Reader take word text label)
open Names (Action Origin Expect)

def setter (name : String) (site : Origin) : Reader Action := fun t => do
  if let some t := take [.word name,.lp,.rp,.semi] t then return (.setNull site false,t)
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.word name] t
  return (.setNull site true,← finish t)

def probe (name : String) (site : Origin) : Reader Action := fun t => do
  let (want,t) ← expected (← take [.word name,.lp,.rp] (← same t))
  return (.check site want,t)

def segment (getter writer : String) (site : Origin) : Reader (List Action) := fun t => do
  let (before,t) ← probe getter site t
  let (action,t) ← setter writer site t
  let (after,t) ← probe getter site t
  return ([before,action,after],t)

def frozen (t : Tokens) : Option Names.Plan := do
  let ((x,initial),t) ← outside t
  let t ← closure "probeBefore" x false (← take [.word "var"] t)
  let t ← closure "setBefore" x true (← take [.semi,.word "var"] t)
  let t ← take [.semi,.word "var",.word "probeParams",.comma,.word "setParams",.comma,
      .word "probeBody",.comma,.word "setBody",.semi] t
  let ((g,y),t) ← namedFunction t
  guard (x == y)
  let t ← closure "probeParams" x false (← take [.word "_",.eq,.lp] t)
  let t ← closure "setParams" x true (← take [.comma] t)
  let t ← closure "probeBody" x false (← take [.rp,.rp,.lc] t)
  let t ← closure "setBody" x true (← take [.semi] t)
  let t ← call "func" g (← take [.semi,.rc,.semi] t)
  let (a,t) ← segment "probeBefore" "setBefore" .before t
  let (b,t) ← segment "probeParams" "setParams" .parameter t
  let (c,[]) ← segment "probeBody" "setBody" .body t | none
  return ⟨g,true,x,initial,a ++ b ++ c⟩
end Read

def parse (t : Tokens) : Option Program := do
  if let some rest := KeyedTable.Read.take [.word "var",.word "args",.semi] t then
    return .arguments (← Read.arguments rest)
  if let some rest := KeyedTable.Read.take [.word "var",.word "probe",.semi] t then
    return .named (← Read.closed rest)
  return .named (← Read.frozen t)
end JsProof.Test262.GeneratorCapture
