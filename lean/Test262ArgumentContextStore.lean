import Test262ArgumentContextRoot

/-! Install the prototype descriptor before entering the function.
A fresh arguments object with no formals has ordinary descriptor operations
on the supported keys. The full callee and iterator are present. No user
code runs while its own length and indexed data properties are created. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentContexts
open Objects DescriptorScripts

open Values

def RootCase.mutate (p : RootCase) (h : Store) : Option Store := do
  let (attrs,t) ← checkValue h p.attributes
  let (.normal _,u) ← defineSingle t false (.object root) (.primitive (.text p.name)) attrs | none
  return u

def capture (strict : Bool) (x : String) (vs : List V) (h : Store) : Store :=
  let (i,t) := h.allocate (Arguments.visible root vs)
  bindName (ArgumentScripts.installMethods strict t i) x (.object i)

def RootCase.run (strict : Bool) (p : RootCase) : Option Store := do
  guard (p.safe strict)
  let base ← DescriptorScripts.run strict true (initial p.bindings) p.bindings
  let h ← p.mutate base
  let vs ← p.values.mapM scalarValue
  guard (decide (vs.length ≤ Arrays.maxLength))
  DescriptorScripts.run strict true (capture strict p.result vs h) p.observations

inductive Program where
  | eval (p : Direct)
  | shadow (p : RootCase)
  deriving Lean.ToExpr, Repr

def parseProgram (ts : Lex.Tokens) : Option Program := do
  guard (contiguous ts)
  let xs := ts.map Lex.Token.kind
  if let some direct := Read.assertion xs then return .eval direct
  return .shadow (← Read.rootCase xs)

def accepts (strict helper : Bool) : Program → Bool
  | .eval p => p.check strict
  | .shadow p => helper && (p.run strict).isSome

def check (m : Modes) (helper : Bool) (p : Program) : Bool :=
  (!m.includes false || accepts false helper p) && (!m.includes true || accepts true helper p)

end JsProof.Test262.ArgumentContexts
