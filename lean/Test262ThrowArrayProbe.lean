import Test262ThrowArrayOperand

/-!
The index variable is initialized at each loop. Every successful iteration performs two ordered Get operations on string data and increments the actual index. Nonempty windows forbid vacuous equality, and checked offsets prevent negative indices.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThrowArray
open JsProof.Values (Text)
open JsProof.Objects (ObjectId)
open ConcatScripts (Realm)
open GeneratorMeta (unpack repack)

structure State where
  heap : Realm
  index : Nat
  probes : Nat

structure Window where
  start : Nat
  stop : Nat
  second : Bool
  offset : Nat
  deriving Lean.ToExpr

def Window.good (w : Window) :=
  w.start < w.stop ∧ w.stop ≤ 6 ∧ w.offset ≤ w.start

instance (w : Window) : Decidable w.good := by
  unfold Window.good
  infer_instance

def load (h : Realm) (i j : ObjectId) : Option (Text × Realm) := do
  let (.primitive (.text x),t) ← RangeScripts.load h i (Objects.Assign.indexKey j) | none
  pure (x,t)

theorem load_iff {h i j x t} : load h i j = some (x,t) ↔
    RangeScripts.load h i (Objects.Assign.indexKey j) = some (str x,t) := by
  constructor
  · intro ok
    obtain ⟨⟨v,u⟩,got,ok⟩ := unpack ok
    cases v with
    | primitive d =>
      cases d with
      | text => cases ok;exact got
      | _ => cases ok
    | _ => cases ok
  · intro ok
    exact repack ok rfl

def compareAt (caught source offset : Nat) (s : State) : Option State := do
  let (x,u) ← load s.heap caught s.index
  let (y,t) ← load u source (s.index - offset)
  guard (x = y)
  pure ⟨t,s.index+1,s.probes+1⟩

def EqualAt (caught source offset : Nat) (s r : State) :=
  ∃ x u t, RangeScripts.load s.heap caught (Objects.Assign.indexKey s.index) = some (str x,u) ∧
    RangeScripts.load u source (Objects.Assign.indexKey (s.index-offset)) = some (str x,t) ∧
    r = ⟨t,s.index+1,s.probes+1⟩

theorem compare_iff {a b k s t} : compareAt a b k s = some t ↔ EqualAt a b k s t := by
  constructor
  · intro ok
    obtain ⟨⟨x,u⟩,first,ok⟩ := unpack ok
    obtain ⟨⟨y,v⟩,second,ok⟩ := unpack ok
    obtain ⟨_,same,last⟩ := unpack ok
    unfold guard at same
    split at same
    · rename_i eq
      cases eq
      exact ⟨_,_,_,load_iff.mp first,load_iff.mp second,(Option.some.inj last).symm⟩
    · cases same
  · rintro ⟨_,_,_,first,second,rfl⟩
    refine repack (load_iff.mpr first) (repack (load_iff.mpr second)
      (repack (x := ()) ?_ rfl))
    unfold guard;rw [ite_eq_left rfl];rfl

theorem EqualAt.paired {a b k s t} (ok : EqualAt a b k s t) :
    ∃ x u, Objects.Get SearchEffects.total s.heap a (Objects.Assign.indexKey s.index)
      (.object a) s.heap.nodes.length (.normal (str x),u) ∧
    Objects.Get SearchEffects.total u b (Objects.Assign.indexKey (s.index-k))
      (.object b) u.nodes.length (.normal (str x),t.heap) := by
  obtain ⟨x,u,_,left,right,rfl⟩ := ok
  exact ⟨x,u,RangeScripts.loading left,RangeScripts.loading right⟩

inductive Scan (a b k : Nat) : Nat → State → State → Prop
  | zero : Scan a b k 0 s s
  | next : EqualAt a b k s u → Scan a b k n u t → Scan a b k (n+1) s t

def walk (a b k : Nat) : Nat → State → Option State
  | 0,s => some s
  | n+1,s => do
    let u ← compareAt a b k s
    walk a b k n u

theorem walk_iff {a b k n s t} : walk a b k n s = some t ↔ Scan a b k n s t := by
  constructor
  · induction n generalizing s with
    | zero => intro ok;cases ok;exact .zero
    | succ n ih =>
      rw [walk]
      intro ok
      obtain ⟨u,one,next⟩ := unpack ok
      exact .next (compare_iff.mp one) (ih next)
  · intro ok
    induction ok with
    | zero => rfl
    | next one _ ih => rw [walk];exact repack (compare_iff.mpr one) ih

theorem Scan.counts {a b k n s t} (ok : Scan a b k n s t) :
    t.index = s.index+n ∧ t.probes = s.probes+n := by
  induction ok with
  | zero => exact ⟨rfl,rfl⟩
  | next one _ ih =>
    obtain ⟨_,_,_,_,_,rfl⟩ := one
    rw [ih.1,ih.2]
    exact ⟨Nat.succ_add _ _,Nat.succ_add _ _⟩

theorem Scan.each {a b k n s t} (ok : Scan a b k n s t) (j : Nat) (valid : j < n) :
    ∃ p q, p.index = s.index+j ∧ EqualAt a b k p q := by
  induction ok generalizing j with
  | zero => exact False.elim (Nat.not_lt_zero _ valid)
  | next one _ ih =>
    cases j with
    | zero => exact ⟨_,_,rfl,one⟩
    | succ j =>
      obtain ⟨p,q,eq,step⟩ := ih j (Nat.lt_of_succ_lt_succ valid)
      obtain ⟨_,_,_,_,_,rfl⟩ := one
      exact ⟨p,q,eq.trans (Nat.succ_add _ _),step⟩

end JsProof.Test262.ThrowArray
