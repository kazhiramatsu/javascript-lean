import Test262IteratorProposalInfiniteInduction

/-! The executable decision reduces only the safe target and expected
Boolean. The proof combines actual method lookup with the induction
over the generator counter, independently of the literal's size. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorProposalInfinite
open Objects
open GeneratorMeta (key)
open IteratorCrossBrand (genFn ownProto)
open Iteration.Proposal (Started Visits scan validate)
open Values (Number)

structure Program where
  needle : Nat
  expected : Bool
  deriving Repr, Lean.ToExpr

def check (p : Program) : Bool := decide (p.needle ≤ 2^53) && p.expected

def Opened (n : Nat) :=
  Get hooks.call input genFn (key "prototype") (.object genFn) input.nodes.length
      (.normal (.object ownProto),input) ∧ input.node id = none ∧
  input.allocate {prototype := some ownProto} = (id,home) ∧
  Get hooks.call home id (key "includes") (.object id) home.nodes.length
    (.normal (.object IteratorProposal.Method.includes.id),home) ∧
  Started context home (.includes (num n) .undef) (.object id)
    (.normal (some (.finite 0),record),home)

theorem opened (n : Nat) : Opened n := by
  have valid : validate (.includes (num n) .undef) = .accept (.search (num n) (.finite 0)) := rfl
  have capture : Iteration.Captured context.hooks home id (.normal record,home) :=
    ⟨(.normal (.object IteratorCrossBrand.nextFn),home),IteratorPlan.static_get rfl _,rfl⟩
  exact ⟨generated.1,generated.2.1,generated.2.2,IteratorPlan.static_get rfl _,
    Iteration.Proposal.start_iff.mp (Iteration.Proposal.captured valid capture)⟩

def Verified (p : Program) :=
  Opened p.needle ∧
  (∀ k < p.needle, (Number.ofNat (k+1)).finiteUnits = some (false,k*2^1074 + 2^1074)) ∧
  ∃ t : Memory, t.extra.count = p.needle+1 ∧ t.extra.closed = true ∧
    Visits hooks record (cursor p.needle) home (.normal .found,t) ∧
    (∀ fuel ≤ p.needle, scan hooks record fuel (cursor p.needle) home = none) ∧
    p.expected = true

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  obtain ⟨within,expected⟩ := Bool.and_eq_true_iff.mp ok
  have safe := of_decide_eq_true within
  obtain ⟨t,count,closed,run,short⟩ := reached safe
  refine ⟨opened p.needle,?_,t,count,closed,run,short,expected⟩
  intro k lt
  have bound : k ≤ ArraySearch.limit := Nat.le_of_succ_le_succ (Nat.lt_of_lt_of_le lt safe)
  exact (exact_increment bound).2

end JsProof.Test262.IteratorProposalInfinite
