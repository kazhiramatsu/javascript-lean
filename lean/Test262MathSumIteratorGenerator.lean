import Test262MathSumArray
import ObjectGeneratorValidate
import ObjectIteratorResult

/-!
A yield-only generator enters the shared branded resume rule. Each call makes a fresh iterator-result object. The done path avoids the value read and the executing phase rejects a recursive next.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathSumIterator
open JsProof.Values JsProof.Objects
open Generator (Phase Located Resumed)
open MathSum (State Fold Rounded Summed box)

structure Cell where
  phase : Phase
  pending : List Number

abbrev Memory := Heap Cell

def slot (id : ObjectId) (h : Memory) (q : ObjectId) : Generator.Slots Unit (List Number) :=
  if q = id then .present () h.extra.phase h.extra.pending else .noState

def set (h : Memory) (phase : Phase) (xs : List Number) : Memory :=
  {h with extra := ⟨phase,xs⟩}

def output (h : Memory) (v : Objects.Value) (done : Bool) : Outcome Cell Objects.Value :=
  let (j,t) := IteratorResult.create h 0 v done
  (.normal (.object j),t)

def enter (h : Memory) : Outcome Cell Objects.Value :=
  match h.extra.pending with
  | [] => output (set h .completed []) .undef true
  | x::xs => output (set h .suspendedYield xs) (box x) false

def machine (id : ObjectId) : Generator.Steps Unit (List Number) Memory Objects.Value where
  slot := slot id
  done h _ := some (output h .undef true)
  start h hit := some (enter (set h .executing hit.context))

def running (id : ObjectId) (h : Memory) :=
  Resumed (machine id) (set h .executing h.extra.pending) () (.object id)
    (.typeError,set h .executing h.extra.pending)

theorem reject_reentry (id : ObjectId) (h : Memory) : running id h := by
  apply Generator.executing (c:=h.extra.pending)
  exact ite_eq_left rfl

def ready (h : Memory) : Prop :=
  h.extra.phase = .suspendedStart ∨ h.extra.phase = .suspendedYield

theorem started (id : ObjectId) (ok : ready h) :
    Resumed (machine id) h () (.object id) (enter (set h .executing h.extra.pending)) := by
  have valid : Generator.Valid ((machine id).slot h) () (.object id)
      ⟨id,h.extra.phase,h.extra.pending⟩ := by
    refine ⟨rfl,ite_eq_left rfl,?_⟩
    cases ok with
    | inl fromStart => rw [fromStart]; intro bad;cases bad
    | inr fromYield => rw [fromYield]; intro bad;cases bad
  apply Resumed.enter valid _ rfl
  cases ok with
  | inl fromStart => rw [fromStart]; intro bad;cases bad
  | inr fromYield => rw [fromYield]; intro bad;cases bad

theorem stopped (id : ObjectId) (done : h.extra.phase = .completed) :
    Resumed (machine id) h () (.object id) (output h .undef true) := by
  exact .closed (g:=⟨id,.completed,h.extra.pending⟩)
    ⟨rfl,by rw [← done]; exact ite_eq_left rfl,by intro bad;cases bad⟩ rfl rfl

structure Emits (id : ObjectId) (h : Memory) (v : Objects.Value) (done : Bool)
    (remaining : List Number) (j : ObjectId) (t : Memory) : Prop where
  before : ready h
  launches : enter (set h .executing h.extra.pending) = (.normal (.object j),t)
  resumes : Resumed (machine id) h () (.object id) (.normal (.object j),t)
  busy : running id h
  fresh : h.node j = none
  room : 1 ≤ t.nodes.length
  doneRead : ∀ calls, Get calls t j IteratorResult.doneKey (.object j) 1
    (.normal (.primitive (.flag done)),t)
  valueRead : done = false → ∀ calls, Get calls t j IteratorResult.valueKey (.object j) 1
    (.normal v,t)
  after : t.extra = ⟨if done then .completed else .suspendedYield,remaining⟩
  keeps : ∀ i o, h.node i = some o → t.node i = some o

theorem produced (id : ObjectId) (ok : ready h) (v : Objects.Value) (done : Bool)
    (xs : List Number)
    (rule : enter (set h .executing h.extra.pending) =
      output (set h (if done then .completed else .suspendedYield) xs) v done) :
    ∃ j t, Emits id h v done xs j t := by
  have active := started id ok
  rw [rule] at active
  let z := set h (if done then .completed else .suspendedYield) xs
  have obj := IteratorResult.created z 0 v done
  exact ⟨_,_,ok,rule,active,reject_reentry id h,obj.1,
    Nat.le_trans (Nat.succ_pos _) (Heap.node_lt obj.2.1),fun c => (obj.reads c).2,
    fun _ c => (obj.reads c).1,obj.2.2.2,obj.2.2.1⟩

theorem yield_one (id : ObjectId) (ok : ready h) (tail : h.extra.pending = x::xs) :
    ∃ j t, Emits id h (box x) false xs j t := by
  apply produced id ok
  rw [tail]
  rfl

theorem exhausted (id : ObjectId) (ok : ready h) (tail : h.extra.pending = []) :
    ∃ j t, Emits id h .undef true [] j t := by
  apply produced id ok
  rw [tail]
  rfl

end JsProof.Test262.MathSumIterator
