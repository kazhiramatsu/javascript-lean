import Test262LexicalCaptureCheck
import Test262AsyncFromSyncSyntax

/-!
Only declarations of x with string literals and zero-parameter captures of x. The lexical variant with later initialization probes x directly first. The hoisted-var variant requires its three full assertion messages.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalCapture
open JsProof.Test262.Runtime (Tokens Lexeme)
open ForOf.Lexical (Atom)
open GeneratorMeta (ascii)
open AsyncFromSync (take tight textToken)

def lex := AsyncFromSync.lexAll

def declaration (shared : Bool) (ts : Tokens) : Option (Atom × Tokens) := do
  let ts ← take [.word (if shared then "var" else "let"),.word "x",.eq] ts
  let (text,ts) ← textToken ts
  pure (.primitive (.text text),← take [.semi] ts)

def function (name : String) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word name,.eq,.word "function",.lp,.rp,.lc,.word "return"] ts
  take [.word "x",.semi,.rc,.semi] (← tight ts)

def assertion (lhs : List Lexeme) (msg : Option String) (ts : Tokens) : Option (Atom × Tokens) := do
  let ts ← take ([.word "assert",.dot,.word "sameValue",.lp] ++ lhs ++ [.comma]) ts
  let (v,ts) ← textToken ts
  let ts ← match msg with
    | none => some ts
    | some text => take [.comma,.str (ascii text)] ts
  pure (.primitive (.text v),← take [.rp,.semi] ts)

def late (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "probe",.semi,.lc] ts
  let (inner,ts) ← declaration false ts
  let ts ← function "probe" ts
  let (outer,ts) ← declaration false (← take [.rc] ts)
  let (x,ts) ← assertion [.word "x"] none ts
  let (y,[]) ← assertion [.word "probe",.lp,.rp] none ts | none
  pure ⟨⟨.late,outer,inner⟩,⟨x,y⟩,none⟩

def early (shared : Bool) (ts : Tokens) : Option Program := do
  let (outer,ts) ← declaration shared ts
  let ts ← function "probeBefore" (← take [.word "var"] ts)
  let ts ← take [.word "var",.word "probeInside",.semi,.lc] ts
  let (inner,ts) ← declaration shared ts
  let ts ← take [.rc] (← function "probeInside" ts)
  let (x,ts) ← assertion [.word "probeBefore",.lp,.rp]
    (if shared then some "reference preceding statement" else none) ts
  let (y,ts) ← assertion [.word "probeInside",.lp,.rp]
    (if shared then some "reference within statement" else none) ts
  if shared then
    let (w,[]) ← assertion [.word "x"] (some "reference following statement") ts | none
    pure ⟨⟨.shared,outer,inner⟩,⟨x,y⟩,some w⟩
  else
    let [] := ts | none
    pure ⟨⟨.lexical,outer,inner⟩,⟨x,y⟩,none⟩

def parse (ts : Tokens) : Option Program :=
  if (take [.word "var",.word "probe"] ts).isSome then late ts
  else early (take [.word "var"] ts).isSome ts

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,lexed,parsed,result⟩ := ok
  exact ⟨ts,p,lexed,parsed,check_iff.mpr result⟩

end JsProof.Test262.LexicalCapture
