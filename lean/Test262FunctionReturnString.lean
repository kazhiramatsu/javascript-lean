import Test262FunctionReturnRun
import Test262FunctionNewRead
import Test262LexicalDynamicBody

/-!
Nested eval and Function strings are rescanned after decoding escapes. Parameters and body are validated separately. The grammar excludes comments and non-ASCII nested sources, so no token in one piece can escape to the generated wrapper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionReturn
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken numberToken)
open FunctionNew.Read (Reader L dot guardEnd rejectIf failure declare)
open FunctionNew (Form)
open GeneratorMeta (ascii)
open ForInGuard (ne)

namespace Read

def inner (s : Values.Text) : Option Tokens := do
  guard (s.all (fun u => u < 128 && u != 47))
  guard ((ScopeEval.Inner.code s).map Char.toNat = s)
  Runtime.Lex.scan false (s.length+1) false (ScopeEval.Inner.code s)

def Scanned (s : Values.Text) (ts : Tokens) :=
  s.all (fun u => u < 128 && u != 47) = true ∧
  (ScopeEval.Inner.code s).map Char.toNat = s ∧
  Runtime.Lex.Scanned false false (ScopeEval.Inner.code s) ts

theorem scanned {s ts} (ok : inner s = some ts) : Scanned s ts := by
  obtain ⟨_,valid,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨_,round,ok⟩ := GeneratorMeta.unpack ok
  exact ⟨ScopeEval.allowed valid,ScopeEval.allowed round,Runtime.Lex.scan_sound ok⟩

def functionText : Reader Values.Text := fun ts => do
  let ts ← take [.word "function",.word "func",.lp,.rp,.lc,.word "return"] ts
  let (s,ts) ← textToken (← tight ts)
  pure (s,← take [.semi,.rc] ts)

def directBody (s : Values.Text) : Option Values.Text := do
  let (v,[]) ← functionText (← inner s) | none
  pure v

theorem direct_body {s v} (ok : directBody s = some v) :
    ∃ ts, Scanned s ts ∧ functionText ts = some (v,[]) := by
  obtain ⟨ts,hit,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨⟨w,t⟩,read,ok⟩ := GeneratorMeta.unpack ok
  cases t <;> cases ok
  exact ⟨_,scanned hit,read⟩

def increment (ts : Tokens) : Option Tokens := do
  take [.increment,.word "arg",.semi] (← tight (← take [.word "return"] ts))

def dynamic (arg code : Values.Text) : Option Unit := do
  let [] ← take [.word "arg"] (← inner arg) | none
  let [] ← increment (← inner code) | none
  pure ()

theorem dynamic_body {arg code} (ok : dynamic arg code = some ()) :
    (∃ ts, Scanned arg ts ∧ take [.word "arg"] ts = some []) ∧
    (∃ ts, Scanned code ts ∧ increment ts = some []) := by
  obtain ⟨a,input,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨rest,read,ok⟩ := GeneratorMeta.unpack ok
  cases rest with
  | cons _ _ => cases ok
  | nil =>
    obtain ⟨b,script,ok⟩ := GeneratorMeta.unpack ok
    obtain ⟨rest,step,ok⟩ := GeneratorMeta.unpack ok
    cases rest <;> cases ok
    exact ⟨⟨_,scanned input,read⟩,⟨_,scanned script,step⟩⟩

def evalStmt : Reader Values.Text := fun ts => do
  let (s,ts) ← textToken (← take [.word "eval",.lp] ts)
  pure (← directBody s,← take [.rp,.semi] ts)

def compileStmt (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "var",.word "__gunc",.eq,.word "Function",.dot,.word "call",.lp,
    .word "this",.comma] ts
  let (arg,ts) ← textToken ts
  let (code,ts) ← textToken (← take [.comma] ts)
  let () ← dynamic arg code
  take [.rp,.semi] ts

end Read

end JsProof.Test262.FunctionReturn
