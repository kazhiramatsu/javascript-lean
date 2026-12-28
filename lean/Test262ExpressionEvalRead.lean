import Test262ExpressionEvalRun

/-!
Only bare direct eval calls to the captured intrinsic are admitted. Bind both arguments, including the string concatenation expression, and the actual expected literals. No declarations or other effects are accepted inside the nested sources.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ExpressionEval
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take)
open ForInGuard (ne testError)
open GeneratorMeta (unpack repack)

abbrev lex := ForInGuard.lex

def input : Tokens → Option (Input × Tokens)
  | ⟨.number n,_⟩::ts => some (.number n,ts)
  | ⟨.str s,_⟩::ts => some (.text s,ts)
  | _ => none

def argument : Tokens → Option (Argument × Tokens)
  | ⟨.str a,_⟩::⟨.plus,_⟩::⟨.word "x",_⟩::⟨.plus,_⟩::⟨.str b,_⟩::ts =>
      some (.concat a b,ts)
  | ⟨.str s,_⟩::ts => some (.literal s,ts)
  | ⟨.word "x",_⟩::ts => some (.variableX,ts)
  | _ => none

def expected : Tokens → Option (Expected × Tokens)
  | ⟨.number n,_⟩::ts => some (.number n,ts)
  | ⟨.word "true",_⟩::ts => some (.flag true,ts)
  | ⟨.word "false",_⟩::ts => some (.flag false,ts)
  | _ => none

def probe (ts : Tokens) : Option (Probe × Tokens) := do
  let (arg,t) ← argument (← take [.word "__evaluated",.eq,.word "eval",.lp] ts)
  let (v,t) ← expected (← take [.rp,.semi,.word "if",.lp,.word "__evaluated",ne] t)
  let t ← take [.rp,.lc] t
  let t ← testError [.plus,.word "__evaluated"] t <|> testError [] t
  pure (⟨arg,v⟩,← take [.rc] t)

def initialTokens := take [.word "var",.word "x",.comma,.word "__evaluated",
  .semi,.word "x",.eq]

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← input (← initialTokens ts)
  let (a,r) ← probe (← take [.semi] t)
  let (b,[]) ← probe r | none
  pure ⟨x,a,b⟩

theorem consumes {ts p} (ok : parse ts = some p) :
    ∃ k t u r, initialTokens ts = some k ∧ input k = some (p.input,t) ∧
      take [.semi] t = some u ∧ probe u = some (p.first,r) ∧ probe r = some (p.second,[]) := by
  obtain ⟨_,first,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,read,ok⟩ := unpack ok
  obtain ⟨_,split,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,one,ok⟩ := unpack ok
  obtain ⟨⟨_,tail⟩,two,ok⟩ := unpack ok
  cases tail <;> cases ok
  exact ⟨_,_,_,_,first,read,split,one,two⟩

end JsProof.Test262.ExpressionEval
