import Test262JSONArrayExitAccess

/-! The expected state is independent of the writer. A setup failure
has no root allocation. Value traversal has exactly one such wrapper.
Both add only a fresh user error after the last successful operation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONArrayExit
open Objects
open Values (checked_all)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

def view (r : Reply) :=
  (r.1,r.2.nodes,r.2.extra.returns,r.2.extra.writes,r.2.extra.failed)

def back (view : Objects.Completion (Option Values.Text) × List Object ×
    List (ObjectId × Values.Text) × List ObjectId × Option JSONTrap.Trap) : Reply :=
  (view.1,⟨view.2.1,⟨view.2.2.1,view.2.2.2.1,view.2.2.2.2⟩⟩)

theorem injective {r r' : Reply} (eq : view r = view r') : r = r' :=
  congrArg back eq

def run (p : Statement) (a : Args) :=
  JSONSetup.run (ops p.site a.source) 4 0 a.initial a.value a.replacer .undef

def expected (p : Statement) (a : Args) := abrupt p.site (beforeThrow a p.path)

def verify (p : Statement) : Option Unit := do
  let a ← args p
  let out ← run p a
  guard (decide (view out = view (expected p a)))
  guard (decide (p.expected = .user))

def Holds (p : Statement) :=
  p.expected = JSONTrap.Expected.user ∧
  ∃ a, args p = some a ∧
    JSONSetup.Run (ops p.site a.source) 4 0 a.initial a.value a.replacer .undef (expected p a)

theorem holds {p} (ok : (verify p).isSome = true) : Holds p := by
  cases ran : verify p with
  | none => rw [ran] at ok;cases ok
  | some u =>
    unfold verify at ran
    obtain ⟨a,built,ran⟩ := bind_some_iff.mp ran
    obtain ⟨out,written,ran⟩ := bind_some_iff.mp ran
    obtain ⟨_,compared,ran⟩ := bind_some_iff.mp ran
    have eq := injective (of_decide_eq_true (acceptedGuard compared))
    rw [eq] at written
    exact ⟨of_decide_eq_true (acceptedGuard ran),a,built,JSONSetup.run_iff.mp written⟩

abbrev Program := List Statement
def good (p : Statement) := (verify p).isSome
def check (p : Program) := p.all good
def Verified (p : Program) := ∀ a ∈ p, Holds a

theorem verified {p} (ok : check p = true) : Verified p :=
  fun _ mem => holds ((checked_all good p).mp ok _ mem)

end JsProof.Test262.JSONArrayExit
