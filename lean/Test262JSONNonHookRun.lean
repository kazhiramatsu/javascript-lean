import Test262JSONNonHookValue

/-! An own non-callable toJSON is ignored as a method, yet the
enumerable data property is still visited in its ordinary key order. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONNonHook
open Objects
open Values (Text checked_all)
open GeneratorMeta (V Store)
open Objects.Assign (bind_some_iff)

structure Statement where
  atom : Atom
  expected : Text
  deriving Repr, Lean.ToExpr

def run (p : Statement) : Option Store := do
  let (v,s) ← build p.atom
  let (i,h) := s.allocate (host v)
  let (out,t) ← JSONSetup.run (ops h) 4 0 h (.object i) .undef .undef
  guard (decide (out = .normal (some p.expected)))
  return t

def Passed (p : Statement) :=
  ∃ v s i h t, build p.atom = some (v,s) ∧ s.allocate (host v) = (i,h) ∧
    (∀ key, JSONWrite.Hook (ops h).writer key (.object i) h (.normal (.object i),h)) ∧
    JSONSetup.Run (ops h) 4 0 h (.object i) .undef .undef (.normal (some p.expected),t)

theorem passed {p t} (ok : run p = some t) : Passed p := by
  unfold run at ok
  obtain ⟨⟨v,s⟩,built,ran⟩ := bind_some_iff.mp ok
  obtain ⟨⟨out,u⟩,written,ran⟩ := bind_some_iff.mp ran
  obtain ⟨_,same,_⟩ := bind_some_iff.mp ran
  rw [of_decide_eq_true (ModuleJSON.acceptedGuard same)] at written
  exact ⟨v,s,_,_,u,built,rfl,fun _ => unchanged (s.node_allocate (host v)),
    JSONSetup.run_iff.mp written⟩

abbrev Program := List Statement
def good (p : Statement) := (run p).isSome
def check (p : Program) := p.all good
def Verified (p : Program) := ∀ a ∈ p, Passed a

theorem verified {p} (ok : check p = true) : Verified p := by
  intro a mem
  have yes := (checked_all good p).mp ok a mem
  unfold good at yes
  cases ran : run a with
  | none => rw [ran] at yes;cases yes
  | some t => exact passed ran

end JsProof.Test262.JSONNonHook
