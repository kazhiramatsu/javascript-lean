import Test262EvalCellsDispatch
import Test262SmStrictSlotsRead

/-!
The original Script builds code from cooked text literals. The helper prepends its directive only for the strict pass. Decode the resulting outer eval, the optional function's directive and the exact source of the second direct eval independently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictEval
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmStrictBehavior (Row Request Model Verified)
open SmStrictSyntax (Shape Decoded analyze mode decoded_iff)
open EvalCells (Store)
open Objects.Compound


abbrev lex := SmGeneratorSyntax.lex
abbrev scheme := SmGeneratorSyntax.scheme
abbrev piece := SmGeneratorSyntax.piece

abbrev Program := List Row

def wanted (ts : Tokens) : Option (SmStrictBehavior.Want × Tokens) := do
  let (v,t) ← textToken (← take [.word "returns",.lp] ts)
  pure (.returns (.primitive (.text v)),← take [.rp] t)

def row (ts : Tokens) : Option (Row × Tokens) := do
  let (code,t) ← SmStrictSlots.literalTail 16 (← take [.word "code",.eq] ts)
  let (a,t) ← wanted (← take [.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word "testLenientAndStrict",.lp,.word "code",.comma] t)
  let (b,t) ← wanted (← take [.comma] t)
  pure (⟨code,a,b⟩,← take [.rp,.comma,.word "true",.rp,.semi] t)

def rows : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← row ts
    pure (x::(← rows n t))

def parse (ts : Tokens) : Option Program := do
  rows 16 (← take [.word "var",.word "code",.semi] ts)

structure Inner where
  directive : Bool
  n : Nat
  inspect : Bool

def inner : Shape Inner := fun strict ts => do
  let (n,t) ← numberToken (← take [.word "var",.word "x",.eq] ts)
  let t ← take [.semi] t
  if t.isEmpty then return ⟨strict,n,false⟩
  let [] ← finish (← take [.word "typeof",.word "x"] t) | none
  pure ⟨strict,n,true⟩

structure Query where
  outer : Bool
  wrapper : Option Bool
  source : Text
  inspectAfter : Bool

def call (ts : Tokens) : Option (Text × Tokens) := do
  let (source,t) ← textToken (← take [.word "eval",.lp] ts)
  pure (source,← take [.rp,.semi] t)

def outer : Shape Query := fun strict ts => do
  if let some t := take [.word "function",.word "test",.lp,.rp,.lc] ts then
    let (own,t) := SmStrictSyntax.prologue t
    let (source,t) ← call t
    let [] ← take [.word "typeof",.word "x",.semi,.rc,.word "test",.lp,.rp,.semi]
      (← tight (← take [.word "return"] t)) | none
    return ⟨strict,some own,source,true⟩
  let (source,t) ← call ts
  if t.isEmpty then return ⟨strict,none,source,false⟩
  let [] ← finish (← take [.word "typeof",.word "x"] t) | none
  pure ⟨strict,none,source,true⟩

def Query.caller (q : Query) := mode q.outer (q.wrapper.getD false)
def Query.privateEval (q : Query) (p : Inner) := (EvalResult.Site.mk q.caller true).strict p.directive

theorem private_iff (q : Query) (p : Inner) :
    q.privateEval p = true ↔
      (q.outer = true ∨ q.wrapper.getD false = true) ∨ p.directive = true := by
  have localRule : ∀ u v w : Bool,
      (mode u v || w) = true ↔ (u = true ∨ v = true) ∨ w = true := by
    intro u v w
    cases u <;> cases v <;> cases w <;> decide
  exact localRule q.outer (q.wrapper.getD false) p.directive

end JsProof.Test262.SmStrictEval
