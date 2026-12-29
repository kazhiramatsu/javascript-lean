import Test262UsingScopeRead

/-!
ECMA-262 draft §§12.10 and 14.3. A restricted using head must have a binding identifier on the same line. Bracket access continues the expression even over a line break. let is an identifier only in the non-strict examples.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingSyntax
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
def lexAll := AsyncFromSync.lexAll

inductive Case where
  | split (value expected : Text)
  | index
  deriving Repr, Lean.ToExpr

def Case.sloppy : Case → Bool
  | .split .. => true
  | .index => false

structure Program where
  async : Bool
  trial : Case
  deriving Repr, Lean.ToExpr

namespace Read
open AsyncFromSync (start take textToken)

def split (t : Tokens) : Option (Case × Tokens) := do
  let t ← take [.word "using"] t
  let hd :: _ := t | none
  guard hd.line
  let (v,t) ← textToken (← take [.word "let",.eq] t)
  let (w,t) ← textToken (← take [.semi,.word "assert",.lp,.word "typeof",.word "let",.same] t)
  let rest ← take [.rp,.semi,.word "var",.word "using",.comma,.word "let",.semi] t
  return (.split v w,rest)

theorem newline {t : Tokens} {v : Case × Tokens} (ok : split t = some v) :
    start "using" t = none := by
  obtain ⟨tail,read,last⟩ := unpack ok
  rw [start,read]
  cases tail with
  | nil => rfl
  | cons hd xs =>
    cases flag : hd.line with
    | false =>
      obtain ⟨u,b,_⟩ := unpack last
      have p := guarded b
      exact False.elim (Bool.false_ne_true (flag.symm.trans p))
    | true => exact ite_eq_left flag

def index (a : Bool) (t : Tokens) : Option (Case × Tokens) := do
  let t ← take [.word "using",.lb,.word "x",.rb] t
  let t ← if a then take [.semi] t else take [.eq,.word "null",.semi] t
  return (.index,t)

theorem bracket (a b : Bool) (tail : Tokens) :
    UsingScope.Read.declaration false (⟨.word "using",a⟩ :: ⟨.lb,b⟩ :: tail) = none := by
  cases b <;> rfl

def globals (t : Tokens) :=
  take [.word "var",.word "using",.eq,.lb,.rb,.comma,.word "x",.eq,.number 0,.semi] t

end Read

def parse (t : Tokens) : Option Program := do
  let before := Read.globals t
  let worker := UsingScope.Read.asyncHead (before.getD t)
  let a := worker.isSome
  let t ← if a then AsyncFromSync.take [.word "await"] (worker.getD [])
    else AsyncFromSync.take [.lc] (before.getD t)
  let (trial,t) ← if before.isSome then Read.index a t else Read.split t
  let [] ← AsyncFromSync.take (if a then [.rc,.rp,.semi] else [.rc]) t | none
  return ⟨a,trial⟩

end JsProof.Test262.UsingSyntax
