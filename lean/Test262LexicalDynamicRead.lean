import Test262LexicalDynamicBody

/-!
Read the complete outer Script before selecting its profile. Only the direct call spelling uses the function environment. Both indirect aliases have an explicit initializer that copies the unmodified intrinsic.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalDynamic
open GeneratorMeta (unpack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken)

def invoked (ts : Tokens) : Option Program := do
  let (source,ts) ← textToken (← take [.eq,.word "eval",.semi,.word "s",.lp] ts)
  let [] ← take [.rp,.semi] ts | none
  let ⟨false,act⟩ ← inner source | none
  pure (.indirect act)

def caught (ts : Tokens) : Option Program := do
  let (source,ts) ← textToken (← take [.eq,.word "eval",.semi,.word "assert",.dot,
    .word "throws",.lp,.word "SyntaxError",.comma,.word "function",.lp,.rp,.lc,
    .word "indirectEval",.lp] ts)
  let [] ← take [.rp,.semi,.rc,.rp,.semi] ts | none
  let ⟨true,.bare x⟩ ← inner source | none
  pure (.caught x)

def functionBody (ts : Tokens) : Option (Body × Tokens) := do
  let (source,ts) ← textToken (← take [.word "Function",.lp] ts)
  pure (← dynamic source,← take [.rp,.semi] ts)

def direct (ts : Tokens) : Option Program := do
  let (source,ts) ← textToken (← take [.lp,.rp,.lc,.word "eval",.lp] ts)
  let [] ← take [.rp,.semi,.rc,.word "testcase",.lp,.rp,.semi] ts | none
  let ⟨false,.bare .arguments⟩ ← inner source | none
  pure .direct

def parse : Tokens → Option Program
  | ⟨.word "var",_⟩ :: ⟨.word "indirectEval",_⟩ :: ts => caught ts
  | ⟨.word "var",_⟩ :: ⟨.word "s",_⟩ :: ts => invoked ts
  | ⟨.word "var",_⟩ :: ⟨.word "f",_⟩ :: ⟨.eq,_⟩ :: ts => do
    let (⟨false,.assign x n⟩,ts) ← functionBody ts | none
    let [] ← take [.word "f",.lp,.rp,.semi] ts | none
    pure (.called x n)
  | [⟨.word "var",_⟩,⟨.word name,_⟩,⟨.semi,_⟩] => do
    pure (.hoisted (← Restricted.read name))
  | ⟨.word "function",_⟩ :: ⟨.word "testcase",_⟩ :: ts => direct ts
  | ⟨.word "function",_⟩ :: ⟨.word "f",_⟩ :: ts => do
    let [] ← take [.lp,.rp,.lc,.word "var",.word "arguments",.semi,.rc] ts | none
    pure .ordinary
  | ts => do
    let (⟨false,.bare x⟩,[]) ← functionBody ts | none
    pure (.createdOnly x)

def read (mode : Mode) (ts : Tokens) : Option Program := do
  let p ← parse ts
  guard (family p = mode)
  pure p

theorem read_iff {mode ts p} : read mode ts = some p ↔
    parse ts = some p ∧ family p = mode := by
  constructor
  · intro h
    obtain ⟨_,parsed,h⟩ := unpack h
    obtain ⟨_,same,h⟩ := unpack h
    cases h
    exact ⟨parsed,ScopeEval.allowed same⟩
  · rintro ⟨h,rfl⟩
    exact GeneratorMeta.repack h (GeneratorMeta.repack (x := ()) (by simp [guard]) rfl)

end JsProof.Test262.LexicalDynamic
