import Test262RegExpCompilePropertiesCommands

/-! One descriptor bag can be installed on either or both objects.
Each subsequent call uses the surviving independent slot store. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileProperties

structure Program where
  setup : Setup
  body : List Command
  deriving Lean.ToExpr

def dispatch (p : Program) : Option RegExpRecompile.Machine := do
  let m ← start p.setup
  let (b,u) ← bind m p.setup
  execute p.setup.name b u p.body

def check (p : Program) := (dispatch p).isSome
def Verified (p : Program) :=
  ∃ m b u t, Started p.setup m ∧ Bound m p.setup b u ∧ Ran p.setup.name b u p.body t

theorem verified (ok : check p = true) : Verified p := by
  cases run : dispatch p with
  | none => rw [check,run] at ok;cases ok
  | some t =>
    obtain ⟨m,entry,rest⟩ := Objects.Assign.bind_some_iff.mp run
    obtain ⟨⟨b,u⟩,made,done⟩ := Objects.Assign.bind_some_iff.mp rest
    exact ⟨m,b,u,t,started entry,bound made,executed done⟩

end JsProof.Test262.RegExpCompileProperties
