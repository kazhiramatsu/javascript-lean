import ObjectArrayAssign
import ObjectArrayEnds
import ObjectDelete
import ObjectIteratorIndexedData

/-! Ordinary shift on a mutable dense array. Numeric reads follow the
prototype chain. Writes are restricted to existing writable own data or
a valid length, so no inherited setter or coercion can be bypassed. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Iteration.Shift

variable {S : Type}

def enforce : Outcome S Bool → Outcome S Unit
  | (.normal true,h) => (.normal (),h)
  | (.normal false,h) | (.typeError,h) => (.typeError,h)
  | (.throwValue v,h) => (.throwValue v,h)

def put (h : Heap S) (i : ObjectId) (k : Key) (v : Value) : Option (Outcome S Unit) := do
  let o ← h.node i
  let (n,true) ← Arrays.lengthOf o | none
  if k = Assign.lengthKey then
    let .primitive (.number x) := v | none
    let m ← Arrays.asLength x
    return enforce (Arrays.store h i (Arrays.resize o n m))
  let some (.data _ true _ _) := o.own k | none
  return enforce (Arrays.store h i (Arrays.writeElement o n true k v))

def ops : ArrayEdit.Ops S where
  base := {
    box := fun _ _ => none
    get := fun h i k => (Indexed.read h i k).map fun v => (.normal v,h)
    has := fun h i k => (search h i k h.nodes.length).map fun v => (.normal v.isSome,h)
    convert := fun h v => match v with
      | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
      | _ => none }
  allocate := fun _ _ _ => none
  create := fun _ _ _ _ => none
  put := put
  erase := fun h i k => (Deletion.remove h i k).map enforce

def first (h : Heap S) (i : ObjectId) : Nat → Option ArrayEnds.Plan
  | 0 => some (ArrayEnds.empty i)
  | n+1 => (Indexed.read h i (Assign.indexKey 0)).map (ArrayEnds.remove i n 0)

def shift (h : Heap S) (i : ObjectId) : Option (Value × Heap S) := do
  let n ← Indexed.size h i
  let plan ← first h i n
  let tr ← ArrayEdit.perform ops h plan.script
  let .normal () := tr.result | none
  return (plan.answer,tr.heap)

def schedule (i : ObjectId) : Nat → List ArrayEdit.Action
  | 0 => [.resize i 0]
  | n+1 => (List.range n).map (fun j => .move i (1+j) j) ++ [.erase i n,.resize i n]

structure Shifted (h : Heap S) (i : ObjectId) (v : Value) (t : Heap S) : Prop where
  moved : ∃ n plan tr, Indexed.size h i = some n ∧
    ArrayEnds.prepare ops h .shift (.object i) [] = some (.normal plan,h) ∧
    (match n with
      | 0 => v = .undef
      | _+1 => ∀ call, Get call h i (Assign.indexKey 0) (.object i) h.nodes.length
          (.normal v,h)) ∧
    ArrayEdit.Steps ops h plan.script tr ∧ tr.result = .normal () ∧
    tr.actions = schedule i n ∧ tr.heap = t ∧ v = plan.answer

variable {h t : Heap S} {i n : Nat} {plan : ArrayEnds.Plan} {v : Value}

theorem prepare (count : Indexed.size h i = some n) :
    ArrayEnds.prepare ops h .shift (.object i) [] =
      (first h i n).map fun p => (.normal p,h) := by
  obtain ⟨x,read,rest⟩ := Assign.bind_some_iff.mp count
  cases x with
  | object | symbol => cases rest
  | primitive d =>
    cases d with
    | number num =>
      cases rest
      have size : ArrayEdit.measure ops h i = some (.normal (ArraySearch.truncate num),h) := by
        unfold ArrayEdit.measure ops
        dsimp only
        rw [read]
        rfl
      rw [ArrayEnds.captured (i := i) (t := h) (by rfl) size]
      cases ArraySearch.toLength (ArraySearch.truncate num) with
      | zero => rfl
      | succ n =>
        unfold ArrayEnds.choose ArrayEnds.take first ops
        dsimp only
        cases Indexed.read h i (Assign.indexKey 0) <;> rfl
    | _ => cases rest

theorem shifted (ok : shift h i = some (v,t)) : Shifted h i v t := by
  obtain ⟨m,count,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨p,head,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨tr,trace,rest⟩ := Assign.bind_some_iff.mp more
  cases outcome : tr.result <;> rw [outcome] at rest
  case typeError => cases rest
  case throwValue => cases rest
  case normal =>
    cases rest
    have steps := ArrayEdit.perform_iff.mp trace
    refine ⟨m,p,tr,count,?_,?_,steps,outcome,?_,rfl,rfl⟩
    · rw [prepare count,head]; rfl
    · cases m with
      | zero => cases head; rfl
      | succ n =>
        obtain ⟨_,read,rfl⟩ := Assign.map_some head
        exact Indexed.get_data read
    · rw [steps.complete outcome]
      cases m with
      | zero => cases head; exact ArrayEnds.empty_writes.1
      | succ n =>
        obtain ⟨_,_,rfl⟩ := Assign.map_some head
        exact ArrayEnds.shift _ _ _

end JsProof.Objects.Iteration.Shift
