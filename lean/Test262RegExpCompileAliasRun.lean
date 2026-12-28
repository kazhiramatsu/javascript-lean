import Test262RegExpCompileAliasStep

/-! ScriptDeclarationInstantiation and source-order evaluation.
An arbitrary number of statements may share or rebind receivers. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileAlias
open RegExpRecompile (Machine initial)

structure Program where
  names : List String
  body : List Statement
  deriving Lean.ToExpr

def execute : Machine → List Statement → Option Machine
  | m,[] => some m
  | m,x :: xs => do execute (← step m x) xs

inductive Ran : Machine → List Statement → Machine → Prop where
  | done : Ran m [] m
  | more : Step m x t → Ran t xs u → Ran m (x :: xs) u

theorem executed (ok : execute m xs = some t) : Ran m xs t := by
  induction xs generalizing m with
  | nil => cases ok;exact .done
  | cons x xs ih =>
    rw [execute] at ok
    obtain ⟨_,ran,rest⟩ := Objects.Assign.bind_some_iff.mp ok
    exact .more (stepped ran) (ih rest)

def dispatch (p : Program) : Option Machine := do
  execute (← declare initial p.names) p.body

def check (p : Program) := (dispatch p).isSome
def Verified (p : Program) := ∃ m t, Declared initial p.names m ∧ Ran m p.body t

theorem verified (ok : check p = true) : Verified p := by
  cases run : dispatch p with
  | none => rw [check,run] at ok;cases ok
  | some t =>
    obtain ⟨m,decl,ran⟩ := Objects.Assign.bind_some_iff.mp run
    exact ⟨m,t,declared decl,executed ran⟩

end JsProof.Test262.RegExpCompileAlias
