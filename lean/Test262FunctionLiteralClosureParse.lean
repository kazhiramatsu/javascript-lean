import Test262FunctionLiteralClosureTableRead

/-! Select the family by the opening form. The reader ignores no code after the final assertion. No branch is selected by a file name or expected string. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionLiteralClosure
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionReturn (Env Frame enter)
open Values (Number)
open FunctionHeritage (take tight startOf assertion)

def parse (ts : Tokens) : Option Program := do
  let t ← startOf ts
  if let ⟨.word "var",_⟩::_ := t then callbacks t else
  if let some _ := take [.word "function",.word "f",.lp,.rp,.lc,.word "var"] t then table t
  else nested t

def check : Program → Bool
  | .named pick expected => decide (kind pick = expected)
  | .callback p => decide (runCalls p = some true)
  | .literal p => decide (compare p = some true)

def Verified : Program → Prop
  | .named pick expected => Captures pick expected
  | .callback p => Observed p
  | .literal p => Compared p

end JsProof.Test262.FunctionLiteralClosure
