import Test262WithCaptureLookupRead

/-!
Preserve the location of each closure expression and all three source-supplied assertions. The direct eval body is parsed as a separate complete var initializer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WithCapture
open GeneratorMeta (unpack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken finish)

def fAssertion (ts : Tokens) := assertion [.word "f",.lp,.rp] (some "f()") ts

def readBefore (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "o",.eq,.lc,.rc,.semi,.word "var",.word "f",.eq] ts
  let t ← finish (← getClosure "foo" t)
  let (value,t) ← bind "foo" (← brace t)
  let (answer,[]) ← fAssertion (← take [.rc] t) | none
  pure ⟨.before value,[answer]⟩

def readInside (ts : Tokens) : Option Program := do
  let (old,t) ← literal (← take [.word "var",.word "o",.eq,.lc,.word "prop",.colon] ts)
  let t ← brace (← take [.rc,.semi,.word "var",.word "f",.semi] t)
  let t ← finish (← getClosure "prop" (← take [.word "f",.eq] t))
  let (next,t) ← literal (← take [.rc,.word "o",.dot,.word "prop",.eq] t)
  let (answer,[]) ← fAssertion (← take [.semi] t) | none
  pure ⟨.after old next,[answer]⟩

def headAndBody (ts : Tokens) : Option (V × Tokens) := do
  let (v,t) ← literal (← take [.rp,.word "var",.word "x",.eq] ts)
  let t ← take [.comma,.word "_",.eq,.word "probeBody",.eq] t
  pure (v,← take [.semi] (← getClosure "x" t))

def probe (name text : String) := assertion [.word name,.lp,.rp] (some text)

def endProbe := probe "probeBody" "reference from statement body"

def readClose (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "probeBody",.semi,.word "with",.lp,.lc,
    .word "x",.colon] ts
  let (old,t) ← literal t
  let (next,t) ← headAndBody (← take [.rc] t)
  let (outer,t) ← bind "x" t
  let (x,t) ← endProbe t
  let (y,[]) ← assertion [.word "x"] (some "reference following statement") t | none
  pure ⟨.close old next outer,[x,y]⟩

def evaluated (source : Values.Text) : Option V := do
  let decl ← ScopeEval.Inner.parse source
  guard (decl.name = "x")
  let v ← decl.initial
  pure (.primitive v)

theorem eval_read {source v} (ok : evaluated source = some v) :
    ∃ d, ScopeEval.Inner.Parsed source ⟨"x",some d⟩ ∧ v = .primitive d := by
  obtain ⟨⟨name,init⟩,parsed,ok⟩ := unpack ok
  obtain ⟨_,same,ok⟩ := unpack ok
  have eq : name = "x" := ScopeEval.allowed same
  subst name
  obtain ⟨d,h,ok⟩ := unpack ok
  change init = some d at h
  cases h
  cases ok
  exact ⟨d,ScopeEval.Inner.parsed parsed,rfl⟩

def readOpen (ts : Tokens) : Option Program := do
  let (outer,t) ← bind "x" ts
  let (field,t) ← literal (← take [.word "var",.word "objectRecord",.eq,.lc,.word "x",.colon] t)
  let t ← getClosure "x" (← take [.rc,.semi,.word "var",.word "probeBefore",.eq] t)
  let (s,t) ← textToken (← take [.semi,.word "var",.word "probeExpr",.comma,.word "probeBody",
    .semi,.word "with",.lp,.word "eval",.lp] t)
  let x ← evaluated s
  let t ← getClosure "x" (← take [.rp,.comma,.word "probeExpr",.eq] t)
  let (next,t) ← headAndBody (← take [.comma,.word "objectRecord"] t)
  let (a,t) ← probe "probeBefore" "reference preceding statement" t
  let (b,t) ← probe "probeExpr" "reference from expression" t
  let (c,[]) ← endProbe t | none
  pure ⟨.openAt outer field x next,[a,b,c]⟩

end JsProof.Test262.WithCapture
