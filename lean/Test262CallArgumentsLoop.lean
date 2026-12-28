import Test262CallArgumentsDetach

/-!
Logical OR suppresses deletion as soon as one index is removed. Logical AND suppresses the typeof observation when false. The delete statement itself remains unconditional in the second loop. Both loops have no formals.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallArguments
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open Objects.Assign (indexKey lengthKey)
open Objects.Arguments (Binding visible size)
open ArgumentScripts (withMethods calleeDescriptor calleeKey)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open Values (Text)
open FunctionReturn (Frame Env enter)

namespace Loop

structure Progress where
  heap : Store
  flag : Bool
  attempts : Nat
  observations : Nat

def visit (all : Bool) (i : Nat) (s : Progress) : Option Progress := do
  if !all && s.flag then pure s else
    let (.normal ok,h) ← Objects.Deletion.remove s.heap 1 (indexKey i) | none
    guard ok
    if all && s.flag then
      let elem ← readAt h i
      pure ⟨h,decide (elem = .undef),s.attempts+1,s.observations+1⟩
    else pure ⟨h,!all,s.attempts+1,s.observations⟩

/-- Fuel is exactly the number of remaining loop bodies. Check the
length after each iteration, including the last condition. -/
def walk (all : Bool) (n : Nat) : Nat → Nat → Progress → Option Progress
  | 0,i,s => do
    guard (i = n)
    guard (count s.heap = some (num n))
    pure s
  | r+1,i,s => do
    guard (i < n)
    guard (count s.heap = some (num n))
    let next ← visit all i s
    walk all n r (i+1) next

def run (strict all : Bool) (args : List V) :=
  walk all args.length args.length 0 ⟨make strict args,all,0,0⟩

theorem admitted {p : Prop} [Decidable p] (ok : p) : guard p = some () := by
  unfold guard
  rw [ite_eq_left ok]
  rfl

theorem next {all n r i t u} {s : Progress} (more : i < n) (length : count s.heap = some (num n))
    (step : visit all i s = some t) (rest : walk all n r (i+1) t = some u) :
    walk all n (r+1) i s = some u := by
  exact repack (admitted more) (repack (admitted length) (repack step rest))

theorem stop {all n} {s : Progress} (length : count s.heap = some (num n)) :
    walk all n 0 n s = some s := by
  exact repack (admitted (show n = n from rfl)) (repack (admitted length) rfl)

theorem skip_rest {n} {s : Progress} (ready : s.flag = true)
    (length : count s.heap = some (num n)) (r i : Nat) (remaining : i + r = n) :
    walk false n r i s = some s := by
  induction r generalizing i with
  | zero =>
    have last : i = n := remaining
    rw [last]
    exact stop length
  | succ r ih =>
    have more : i < n := by
      rw [← remaining,Nat.add_succ]
      exact Nat.succ_le_succ (Nat.le_add_right _ _)
    have hit : visit false i s = some s := by
      unfold visit
      rw [ready]
      rfl
    have rest : (i+1) + r = n := by rw [Nat.add_right_comm]; exact remaining
    exact next more length hit (ih (i+1) rest)

theorem checked {n r i s t all} (done : walk all n r i s = some t) :
    count t.heap = some (num n) ∧ i + r = n := by
  induction r generalizing i s with
  | zero =>
    obtain ⟨_,stop,done⟩ := unpack done
    obtain ⟨_,length,e⟩ := unpack done
    cases e
    exact ⟨ScopeEval.allowed length,ScopeEval.allowed stop⟩
  | succ r ih =>
    obtain ⟨_,_,done⟩ := unpack done
    obtain ⟨_,_,done⟩ := unpack done
    obtain ⟨_,_,done⟩ := unpack done
    obtain ⟨last,rem⟩ := ih done
    rw [Nat.add_right_comm] at rem
    exact ⟨last,rem⟩

def input (a b : Text) (x y : Nat) : List V :=
  [.primitive (.text a),.primitive (.text b),num x,num y]

def removed (h : Store) (i : Nat) : Store :=
  h.setNode 1 (((h.node 1).getD {}).erase (indexKey i))

theorem first (strict : Bool) (a b : Text) (x y : Nat) :
    ∃ s, run strict false (input a b x y) = some s ∧ s.flag = true ∧
      s.attempts = 1 ∧ s.observations = 0 ∧ count s.heap = some (num 4) ∧
      readAt s.heap 0 = some .undef ∧ readAt s.heap 1 = some (.primitive (.text b)) ∧
      readAt s.heap 2 = some (num x) ∧ readAt s.heap 3 = some (num y) := by
  let s := Progress.mk (removed (make strict (input a b x y)) 0) true 1 0
  refine ⟨s,?_⟩
  cases strict <;> refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ <;>
    change walk _ 4 4 0 _ = some s <;>
    refine next (by decide) rfl rfl ?_ <;> refine next (by decide) rfl rfl ?_ <;>
    refine next (by decide) rfl rfl ?_ <;> refine next (by decide) rfl rfl ?_ <;>
    exact stop rfl

theorem every (strict : Bool) (a b : Text) (x y : Nat) :
    ∃ s, run strict true (input a b x y) = some s ∧ s.flag = true ∧
      s.attempts = 4 ∧ s.observations = 4 ∧ count s.heap = some (num 4) ∧
      readAt s.heap 0 = some .undef ∧ readAt s.heap 1 = some .undef ∧
      readAt s.heap 2 = some .undef ∧ readAt s.heap 3 = some .undef := by
  let s := Progress.mk (removed (removed (removed (removed
    (make strict (input a b x y)) 0) 1) 2) 3) true 4 4
  refine ⟨s,?_⟩
  cases strict <;> refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ <;>
    change walk _ 4 4 0 _ = some s <;>
    refine next (by decide) rfl rfl ?_ <;> refine next (by decide) rfl rfl ?_ <;>
    refine next (by decide) rfl rfl ?_ <;> refine next (by decide) rfl rfl ?_ <;>
    exact stop rfl

end Loop

end JsProof.Test262.CallArguments
