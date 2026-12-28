import Test262RegExpFactoryInit

/-! Test, reference evaluation, fresh RegExp allocation, array exotic
write, then prefix increment. Both modes read and update the same
global var. The numeric proof is in units of 2^-1074. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpFactory
open Objects
open Values (Number)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpModifier (Entered entered createRx)
open RegExpIterator (globalId)
open StringScripts (getter)
open StringFlags (Realm)
open PrimitiveHome (key)

def counterRef (p : Program) (n : Nat) : Lookup := ⟨globalId,key p.counter,number n⟩
def references (p : Program) (a : ObjectId) (n : Nat) :=
  [counterRef p n,RegExpBirth.lookup p.array a,counterRef p n]

def Incremented (n : Nat) :=
  (Number.ofNat n).finiteUnits = some (false,n*2^1074) ∧
  (Number.ofNat (n+1)).finiteUnits = some (false,n*2^1074 + 2^1074)

theorem incremented (small : n+1 ≤ 2^53) : Incremented n := by
  refine ⟨Number.natural_exact (Nat.le_of_succ_le small),?_⟩
  rw [Number.natural_exact small,Nat.succ_mul]

def step (p : Program) (a : ObjectId) (n : Nat) (r : Realm) : Option Realm :=
  if n < p.count ∧ p.count ≤ 2^53 ∧ resolve r.heap (references p a n) then do
    let (_,i,s) ← createRx r p.rhs
    if i ≠ globalId ∧ i ≠ a then
      let h ← Arrays.insertAtEnd s.heap a n (.object i)
      if (counterRef p n).check h then
        let t ← GlobalVar.write globalId h (key p.counter) (number n) (number (n+1))
        return {s with heap := t}
      else none
    else none
  else none

structure Advanced (p : Program) (a : ObjectId) (n : Nat) (r t : Realm) : Prop where
  test : (Number.ofNat n).lt (Number.ofNat p.count) = true
  lhs : Resolved r.heap (references p a n)
  update : ∃ q i s h, Entered r p.rhs q i s ∧ i ≠ globalId ∧ i ≠ a ∧
    Arrays.Inserted s.heap a n (.object i) h ∧ (counterRef p n).Read h ∧
    Incremented n ∧ t.scope = s.scope ∧
    (∀ strict, GlobalVar.Assigned globalId getter strict h (key p.counter)
      (number n) (number (n+1)) t.heap) ∧
    ∀ k, k ≠ globalId → t.heap.node k = h.node k

theorem write_frame (ok : GlobalVar.write globalId h k old v = some t) (ne : j ≠ globalId) :
    t.node j = (h : StringScripts.World).node j := by
  obtain ⟨o,_,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,_,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact Heap.node_setNode_other _ ne _

theorem advanced (ok : step p a n r = some t) : Advanced p a n r t := by
  unfold step at ok
  split at ok
  next pre =>
    obtain ⟨lt,lim,refs⟩ := pre
    have bound : n+1 ≤ 2^53 := Nat.le_trans lt lim
    obtain ⟨⟨q,i,s⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    dsimp only at rest
    split at rest
    next ne =>
      obtain ⟨h,set,rest⟩ := Assign.bind_some_iff.mp rest
      split at rest
      next hit =>
        obtain ⟨u,put,done⟩ := Assign.bind_some_iff.mp rest
        cases done
        refine ⟨?_,resolved refs,q,i,s,h,entered made,ne.1,ne.2,Arrays.inserted set,
          Lookup.read hit,incremented bound,rfl,GlobalVar.assigned getter put,
          fun _ diff => write_frame put diff⟩
        rw [Number.natural_lt (Nat.le_of_succ_le bound) lim,decide_eq_true lt]
      next => cases rest
    next => cases rest
  next => cases ok

end JsProof.Test262.RegExpFactory
