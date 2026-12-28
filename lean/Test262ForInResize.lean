import Test262ForInResizeFamily

/-!
Conditional conformance only. Diagnose the exact source in both
Script modes and derive both successful and failing permitted orders
for either allowed constructor roster.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInResize
open JsProof.Objects.TypedArrays (Element View Witness)
open JsProof.Values (Text)
open GeneratorMeta (ascii)
open ForOf.Resize (constructors)


open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take textToken numberToken lexAll)

def parse (ts : Tokens) : Option Program := do
  let ts ← take [.word "let",.word "rab",.eq,.word "CreateResizableArrayBuffer",.lp] ts
  let (size,ts) ← numberToken ts
  let ts ← take [.comma] ts
  let (maximum,ts) ← numberToken ts
  let ts ← take [.rp,.semi,.word "for",.lp,.word "let",.word "ctor",.word "of",.word "ctors",
    .rp,.lc,.word "const",.word "ta",.eq,.word "new",.word "ctor",.lp,.word "rab",.comma,
    .number 0,.comma] ts
  let (count,ts) ← numberToken ts
  let ts ← take [.rp,.semi,.word "let",.word "keys",.eq,.str [],.semi,.word "for",.lp,
    .word "const",.word "key",.word "in",.word "ta",.rp,.lc,.word "keys",.addEq,.word "key",
    .semi,.rc,.word "assert",.dot,.word "sameValue",.lp,.word "keys",.comma] ts
  let (expected,ts) ← textToken ts
  let [] ← take [.rp,.semi,.rc] ts | none
  pure ⟨size,maximum,count,expected⟩

def Diagnostic (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧ Valid p ∧
    (∀ e, (record p e).view.Fits p.size ∧ (record p e).length = some 3 ∧
            indices (record p e) = [0,1,2]) ∧
    ∀ float16, Boundary p float16

theorem diagnose_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Diagnostic strict (script strict raw) := by
  have valid := check_iff.mp ok
  exact ⟨ts,p,lexedWith lexAll bind comment tokens strict,parsed,valid,
    fun e => ⟨fits valid e,fixed valid e,ascending valid e⟩,boundary valid⟩

theorem replay {strict src} (ok : Diagnostic strict src) :
    ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧ check p = true ∧
      ∀ float16, Boundary p float16 := by
  obtain ⟨ts,p,lexed,parsed,valid,_,result⟩ := ok
  exact ⟨ts,p,lexed,parsed,check_iff.mpr valid,result⟩

end JsProof.Test262.ForInResize
