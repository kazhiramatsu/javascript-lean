import Test262RegExpCompileCoercionBody

/-! Assertion thunks invoke the guarded method once each. The
conversion outcome is retained for every following observation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileCoercion
open RegExpRecompile (Machine)
open Objects (ObjectId)

structure Program where
  setup : Setup
  body : List Command
  deriving Lean.ToExpr

def execute (setup : Setup) (i : Sites) : Machine → List Command → Option Machine
  | m,[] => some m
  | m,x :: xs => do execute setup i (← step setup i m x) xs

inductive Ran (setup : Setup) (i : Sites) : Machine → List Command → Machine → Prop where
  | done : Ran setup i m [] m
  | more : Step setup i m x t → Ran setup i t xs u → Ran setup i m (x :: xs) u

theorem executed (ok : execute setup i m xs = some t) : Ran setup i m xs t := by
  induction xs generalizing m with
  | nil => cases ok;exact .done
  | cons x xs ih =>
    rw [execute] at ok
    obtain ⟨_,ran,rest⟩ := Objects.Assign.bind_some_iff.mp ok
    exact .more (stepped ran) (ih rest)

def dispatch (p : Program) : Option Machine := do
  let (i,m) ← prepare p.setup
  execute p.setup i m p.body

def check (p : Program) := (dispatch p).isSome
def Verified (p : Program) := ∃ i m t, Prepared p.setup i m ∧ Ran p.setup i m p.body t

theorem verified (ok : check p = true) : Verified p := by
  cases run : dispatch p with
  | none => rw [check,run] at ok;cases ok
  | some t =>
    obtain ⟨⟨i,m⟩,decl,ran⟩ := Objects.Assign.bind_some_iff.mp run
    exact ⟨i,m,t,prepared decl,executed ran⟩

end JsProof.Test262.RegExpCompileCoercion
