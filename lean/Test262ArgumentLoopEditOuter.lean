import Test262ArgumentLoopEditRule

/-! A successful body establishes every local activation. The only escaped result is success, so repeating a call does not alias its discarded local arguments object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentLoopEdit
open Objects
open Values (Datum Text)
open DescriptorScripts (Statement)
open ArgumentScripts (Frame Steps)

def test (strict : Bool) (b : Block) :=
  (decide (0 < b.count) && small b.count) && (run strict b).isSome

theorem invokes {strict b} (ok : test strict b = true) :
    0 < b.count ∧ Repeated strict b 0 := by
  obtain ⟨bounds,exec⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨positive,limit⟩ := Bool.and_eq_true_iff.mp bounds
  cases eq : run strict b with
  | none => rw [eq] at exec;cases exec
  | some t =>
    exact ⟨of_decide_eq_true positive,
      repeated (returns eq) (exact_bound limit) (Nat.zero_add _)⟩

def all (strict : Bool) : List String → Program → Bool
  | _,[] => true
  | names,b::bs =>
    (!names.contains b.name && test strict b) && all strict (b.name::names) bs

inductive Runs (strict : Bool) : List String → Program → Prop where
  | empty : Runs strict names []
  | next {names : List String} {b : Block} (fresh : (!names.contains b.name) = true)
      (positive : 0 < b.count) (calls : Repeated strict b 0)
      (tail : Runs strict (b.name::names) bs) : Runs strict names (b::bs)

theorem runs {strict names blocks} (ok : all strict names blocks = true) :
    Runs strict names blocks := by
  induction blocks generalizing names with
  | nil => exact .empty
  | cons b bs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨fresh,check⟩ := Bool.and_eq_true_iff.mp head
    obtain ⟨positive,calls⟩ := invokes check
    exact .next fresh positive calls (ih tail)

end JsProof.Test262.ArgumentLoopEdit
