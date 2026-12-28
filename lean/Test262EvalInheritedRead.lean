import Test262EvalInheritedExecute

/-!
Scope is restricted to three direct calls and exact assertion sequence. Both modes enforce the full inner text, including the counter guard and all relevant statement endings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalInherited
open Values (Text)
open GeneratorMeta (V key ascii num unpack repack poisonCall hidden fn link)
open Objects (Object Descriptor)
open FunctionNew.Read (Reader)
open AsyncFromSync (take textToken numberToken)
open EvalResult (Site Engine)
open EvalStrictness (Increment Before unresolvable inherited throwMissing reference)

inductive Program where
  | errors (x y z : Text)
  | counts (x y z : Increment)
  deriving Lean.ToExpr

def lex := AsyncFromSync.lexAll

namespace Read

def raises (error : String) : Reader Text := fun t => do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word error,.comma,.word "function",.lp,.rp,.lc] t
  let (s,t) ← EvalStrictness.Read.source true t
  pure (s,← take [.rc,.rp,.semi] t)

def trial : Reader Program := fun ts => do
  let (x,t) ← raises "SyntaxError" ts
  let (y,t) ← raises "SyntaxError" t
  let (z,t) ← raises "ReferenceError" t
  pure (.errors x y z,t)

def increment : Reader Increment := fun ts => do
  let (s,t) ← EvalStrictness.Read.source true ts
  let (n,t) ← numberToken (← take [.word "assert",.dot,.word "sameValue",.lp,.word "count",.comma] t)
  pure (⟨s,n⟩,← take [.rp,.semi] t)

def sequence : Reader Program := fun t => do
  let (x,t) ← increment (← take [.word "var",.word "count",.eq,.number 0,.semi] t)
  let (y,t) ← increment t
  let (z,t) ← increment t
  pure (.counts x y z,t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.trial ts <|> Read.sequence ts | none
  pure p

def succeeds : Bool → Program → Bool
  | true,.errors x y z =>
    (decide (diagnose x = some .reserved) && decide (diagnose y = some .objectEnv)) &&
      decide (EvalStrictness.readBody z = some ⟨false,.assign⟩)
  | false,.counts x y z => (x.ok .reserved 1 && y.ok .objectEnv 2) && z.ok .missing 3
  | _,_ => false

def Checked : Bool → Program → Prop
  | true,.errors x y z => Denied x y z
  | false,.counts x y z =>
    x.hits .reserved 1 ∧ y.hits .objectEnv 2 ∧ z.hits .missing 3 ∧ Counts x y z
  | _,_ => False

theorem succeeds_iff (strict : Bool) (p : Program) : succeeds strict p = true ↔ Checked strict p := by
  cases strict <;> cases p
  · exact ⟨fun eq => (by cases eq), False.elim⟩
  · rw [succeeds,Checked,Bool.and_eq_true,Bool.and_eq_true,
      Increment.ok_iff,Increment.ok_iff,Increment.ok_iff]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,c,countEffects a b c⟩,fun ⟨a,b,c,_⟩ => ⟨⟨a,b⟩,c⟩⟩
  · rw [succeeds,Checked,Bool.and_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => denied a b c,fun ok => ⟨⟨ok.first,ok.second⟩,ok.last⟩⟩
  · exact ⟨fun eq => (by cases eq),False.elim⟩

end JsProof.Test262.EvalInherited
