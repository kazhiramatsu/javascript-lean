import Test262RegExpCompileGuardBody

/-! Assertion thunks invoke the guarded method once each. The
current receiver's lastIndex may be observed before and after them. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileGuard
open RegExpRecompile (Machine)
open Objects (ObjectId)

structure Program where
  site : Site
  body : List Command
  deriving Lean.ToExpr

def execute (site : Site) (i : ObjectId) : Machine → List Command → Option Machine
  | m,[] => some m
  | m,x :: xs => do execute site i (← step site i m x) xs

inductive Ran (site : Site) (i : ObjectId) : Machine → List Command → Machine → Prop where
  | done : Ran site i m [] m
  | more : Step site i m x t → Ran site i t xs u → Ran site i m (x :: xs) u

theorem executed (ok : execute site i m xs = some t) : Ran site i m xs t := by
  induction xs generalizing m with
  | nil => cases ok;exact .done
  | cons x xs ih =>
    rw [execute] at ok
    obtain ⟨_,ran,rest⟩ := Objects.Assign.bind_some_iff.mp ok
    exact .more (stepped ran) (ih rest)

def dispatch (p : Program) : Option Machine := do
  let (i,m) ← prepare p.site
  execute p.site i m p.body

def check (p : Program) := (dispatch p).isSome
def Verified (p : Program) := ∃ i m t, Prepared p.site i m ∧ Ran p.site i m p.body t

theorem verified (ok : check p = true) : Verified p := by
  cases run : dispatch p with
  | none => rw [check,run] at ok;cases ok
  | some t =>
    obtain ⟨⟨i,m⟩,decl,ran⟩ := Objects.Assign.bind_some_iff.mp run
    exact ⟨i,m,t,prepared decl,executed ran⟩

end JsProof.Test262.RegExpCompileGuard
