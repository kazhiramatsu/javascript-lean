import Test262IteratorProposalClosingOpen
import Test262IteratorProposalDirectProofs

/-! Shared opening rules for both iterator prototype calls and
Function.prototype.call applied to a plain receiver. Expose the
captured record to the entire stream of subsequent helper requests. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.IteratorProposalStream
open Objects
open IteratorTrace (Memory Cell helperProto)
open IteratorProposal (Method)
open IteratorProposalClosing (Frame create readAt)
open IteratorProposalDirect (context getRecord prepared Actual)
open IteratorProposalCall (Bound)
open IteratorProposalSequence (value)
open IteratorProposalFirst (isLazy)
open IteratorPlan (staticRead static_get)
open Iteration.Proposal (validate Started)
open GeneratorMeta (key guarded)

abbrev Hooks := Assignment.Closing.Hooks Cell

def lookup (h : Memory) (i : ObjectId) (m : Method) (borrow : Bool) :=
  borrow || decide (staticRead h i (key m.name) = some (.object m.id))

theorem resolved {h i m borrow} (ok : lookup h i m borrow = true) (direct : borrow = false) :
    readAt h (key m.name) i m.id := by
  subst borrow
  exact static_get (of_decide_eq_true ok)

def arg (n : Nat) : Actual := ⟨value n,none⟩

def launch (ops : Hooks) (h : Memory) (i : ObjectId) (m : Method)
    (borrow : Bool) (n : Nat) : Option (Frame × Memory) := do
  guard (lookup h i m borrow)
  let .accept p := validate ((arg n).args m) | none
  guard (isLazy p)
  let (.normal (_,r),u) ← getRecord ops h m (.object i) (arg n) borrow | none
  return create i u p r

def Launched (ops : Hooks) (h : Memory) (i : ObjectId) (m : Method)
    (borrow : Bool) (n : Nat) (f : Frame) (t : Memory) :=
  (borrow = false → readAt h (key m.name) i m.id) ∧ (borrow = true → Bound h m) ∧
  ∃ p k r u, validate ((arg n).args m) = .accept p ∧ isLazy p = true ∧
    Started (context ops) h ((arg n).args m) (.object i) (.normal (k,r),u) ∧
    u.node f.helper = none ∧ t.node f.helper = some {prototype := some helperProto} ∧
    t.extra.phase = .suspendedStart ∧ create i u p r = (f,t)

theorem launched {ops h i m borrow n f t} (ok : launch ops h i m borrow n = some (f,t)) :
    Launched ops h i m borrow n f t := by
  unfold launch at ok
  obtain ⟨_,found,ok⟩ := Assign.bind_some_iff.mp ok
  cases val : validate ((arg n).args m) with
  | reject => rw [val] at ok; cases ok
  | accept p =>
    rw [val] at ok
    obtain ⟨_,deferred,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨status,u⟩,started,ok⟩ := Assign.bind_some_iff.mp ok
    cases status with
    | normal pair =>
      obtain ⟨k,r⟩ := pair
      obtain ⟨viaCall,direct⟩ := prepared started
      cases ok
      exact ⟨resolved (guarded found),viaCall,p,k,r,u,val,guarded deferred,direct,
        u.allocate_fresh {prototype := some helperProto},u.node_allocate _,rfl,rfl⟩
    | _ => cases ok

end JsProof.Test262.IteratorProposalStream
