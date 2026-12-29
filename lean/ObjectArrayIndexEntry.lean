import ObjectArrayDescriptor
import ObjectCollectDescriptors

/-!
An ordinary descriptor source, or a singleton collection, followed by
the indexed branch of array [[DefineOwnProperty]]. All effects of
conversion precede validation against the target in the updated heap.
An unsupported attempt, including a rejection, has no success proof.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Arrays.IndexEntry
open Properties

variable {S : Type}

inductive Via where
  | descriptor (source : ObjectId)
  | bag (source : ObjectId)
  deriving Repr, Lean.ToExpr

def read (ops : Hooks S) (fuel : Nat) (h : Heap S) (k : Key) :
    Via → Option (Fields × Heap S)
  | .descriptor i => do
    let (.normal fields,t) ← toDescriptor ops h fuel (.object i) | none
    return (fields,t)
  | .bag i => do
    let o ← h.node i
    let (.normal [(q,fields)],t) ← collect ops fuel h i o.ownKeys | none
    if q = k then some (fields,t) else none

def Read (ops : Hooks S) (fuel : Nat) (h : Heap S) (k : Key) (d : Fields) (t : Heap S) :
    Via → Prop
  | .descriptor i => Converts ops i fuel h {} order (.normal d,t)
  | .bag i => ∃ o, h.node i = some o ∧ Collects ops fuel i h o.ownKeys (.normal [(k,d)],t)

variable {ops : Hooks S} {fuel : Nat} {h t z : Heap S} {k : Key} {r : Via}
  {d : Fields} {target : ObjectId}

theorem read_iff : read ops fuel h k r = some (d,t) ↔ Read ops fuel h k d t r := by
  cases r with
  | descriptor i =>
    constructor
    · intro ok
      obtain ⟨⟨v,u⟩,got,done⟩ := Assign.bind_some_iff.mp ok
      cases v <;> cases done
      exact convert_iff.mp got
    · intro ok
      exact Assign.bind_some_iff.mpr ⟨(.normal d,t),convert_iff.mpr ok,rfl⟩
  | bag i =>
    constructor
    · intro ok
      obtain ⟨o,hit,next⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨v,u⟩,got,done⟩ := Assign.bind_some_iff.mp next
      cases v with
      | normal xs =>
        match xs with
        | [(q,f)] =>
          change (if q = k then some (f,u) else none) = _ at done
          by_cases eq : q = k
          · rw [ite_eq_left eq] at done
            cases eq
            cases done
            exact ⟨o,hit,collect_iff.mp got⟩
          · rw [ite_eq_right eq] at done
            cases done
        | [] | _::_::_ => cases done
      | _ => cases done
    · rintro ⟨o,hit,got⟩
      refine Assign.bind_some_iff.mpr ⟨o,hit,Assign.bind_some_iff.mpr
        ⟨_,collect_iff.mpr got,?_⟩⟩
      exact ite_eq_left (rfl : k = k)

def apply (ops : Hooks S) (fuel : Nat) (h : Heap S) (target : ObjectId) (k : Key)
    (r : Via) : Option (Heap S) := do
  let _ ← k.arrayIndex
  let (d,t) ← read ops fuel h k r
  let o ← t.node target
  let (n,w) ← lengthOf o
  let next ← element o n w k d
  return t.setNode target next

def Applied (ops : Hooks S) (fuel : Nat) (h : Heap S) (target : ObjectId) (k : Key)
    (r : Via) (z : Heap S) : Prop :=
  ∃ i d t o n w next, k.arrayIndex = some i ∧ Read ops fuel h k d t r ∧
    t.node target = some o ∧ lengthOf o = some (n,w) ∧ Element o n w k d next ∧
    z = t.setNode target next

theorem apply_iff : apply ops fuel h target k r = some z ↔ Applied ops fuel h target k r z := by
  constructor
  · intro ok
    obtain ⟨i,idx,step⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨d,t⟩,got,step⟩ := Assign.bind_some_iff.mp step
    obtain ⟨o,hit,step⟩ := Assign.bind_some_iff.mp step
    obtain ⟨⟨n,w⟩,size,step⟩ := Assign.bind_some_iff.mp step
    obtain ⟨next,write,done⟩ := Assign.bind_some_iff.mp step
    cases done
    exact ⟨i,d,t,o,n,w,next,idx,read_iff.mp got,hit,size,element_iff.mp write,rfl⟩
  · rintro ⟨i,d,t,o,n,w,next,idx,got,hit,size,write,rfl⟩
    refine Assign.bind_some_iff.mpr ⟨i,idx,?_⟩
    refine Assign.bind_some_iff.mpr ⟨(d,t),read_iff.mpr got,?_⟩
    refine Assign.bind_some_iff.mpr ⟨o,hit,?_⟩
    refine Assign.bind_some_iff.mpr ⟨(n,w),size,?_⟩
    exact Assign.bind_some_iff.mpr ⟨next,element_iff.mpr write,rfl⟩

theorem Applied.result (done : Applied ops fuel h target k r z) :
    ∃ i d t o n w next actual, k.arrayIndex = some i ∧ Read ops fuel h k d t r ∧
      t.node target = some o ∧ lengthOf o = some (n,w) ∧
      Allowed o.extensible (o.own k) d actual ∧ z.node target = some next ∧
      next.own k = some actual ∧ lengthOf next = some (max n (i+1),w) ∧
      (∀ q, q ≠ k → q ≠ Assign.lengthKey → next.own q = o.own q) ∧
      z = t.setNode target next := by
  obtain ⟨i,d,t,o,n,w,next,idx,got,hit,size,write,rfl⟩ := done
  obtain ⟨actual,allowed,slot⟩ := write
  have defined := define_slot_iff.mpr slot
  exact ⟨i,d,t,o,n,w,next,actual,idx,got,hit,size,allowed,Heap.node_setNode hit _,
    defined_slot defined,defined_length defined idx size,fun _ => defined_frame defined,rfl⟩

end JsProof.Objects.Arrays.IndexEntry
