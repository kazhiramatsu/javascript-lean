import Test262WithStrictObserve
import Test262WithStrictDecode

/-!
Bind both the caller's execution mode and the entire source of each dynamic constructor. In Statement position let must be followed by an ASI boundary before the separate statement inside the skipped block.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WithStrict
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken)
open GeneratorMeta (unpack ascii)

def blockRead (ts : Tokens) : Option Program := do
  let (s,t) ← textToken (← take [.lp,.lc,.rc,.rp,.lc] ts)
  complete [.semi,.rc] t
  pure (.block s)

def before : List Lexeme :=
  [.lp,.word "false",.rp,.lc,.word "with",.lp,.lc,.rc,.rp,.word "let"]

def skippedRead (ts : Tokens) : Option Program := do
  let (term,t) ← LetLine.afterLet (← take before ts)
  complete [.rc] t
  pure (.skipped term)

theorem inserted {ts p} (ok : skippedRead ts = some p) :
    ∃ a tail, take before ts = some (a::tail) ∧ a.line = true ∧
    (a.lexeme = .lc ∨ a.lexeme = .word "x") := by
  obtain ⟨_,head,ok⟩ := unpack ok
  obtain ⟨⟨term,t⟩,rest,_⟩ := unpack ok
  obtain ⟨a,tail,rfl,line,shape⟩ := LetLine.inserted rest
  exact ⟨a,tail,head,line,shape.imp And.left And.left⟩

def dynamicRead (caught bind : Bool) (ts : Tokens) : Option Program := do
  let (s,t) ← textToken (← take [.word "Function",.lp] ts)
  complete (if caught then [.rp,.semi,.rc,.rp,.semi] else [.rp,.semi]) t
  pure (.dynamic caught bind s (← decode s))

theorem completeBody {caught bind ts p} (ok : dynamicRead caught bind ts = some p) :
    ∃ s b, p = .dynamic caught bind s b ∧ decode s = some b := by
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨⟨s,_⟩,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨b,body,h⟩ := unpack ok
  cases h
  exact ⟨_,_,rfl,body⟩

def rejectedRead (ts : Tokens) : Option Program := do
  let ts ← take [.dot,.word "throws",.lp,.word "SyntaxError",.comma,
    .word "function",.lp,.rp,.lc] ts
  match ts with
  | ⟨.word "var",_⟩::⟨.word "f",_⟩::⟨.eq,_⟩::tail => dynamicRead true true tail
  | _ => dynamicRead true false ts

def parse : Tokens → Option Program
  | ⟨.word "with",_⟩::ts => blockRead ts
  | ⟨.word "if",_⟩::ts => skippedRead ts
  | ⟨.word "assert",_⟩::ts => rejectedRead ts
  | ts => dynamicRead false false ts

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

end JsProof.Test262.WithStrict
