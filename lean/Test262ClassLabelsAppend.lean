import Test262ClassLabelsCount
import ObjectArrayDefine
import ObjectArrayIndex
import ObjectArrayEnds
import ObjectDefineOwn
import Test262TargetSuperClass

/-!
An unmodified native push appends a labelled value to a dense array. A static field defines x with the length returned by the call. A block discards that return value. The class descriptor is updated through OrdinaryDefineOwnProperty.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassLabels
open JsProof.Objects
open JsProof.Values (Text Number)
open GeneratorMeta (V key flag num ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight numberToken textToken)

namespace Order
open Arrays (lengthOf withLength maxLength)
open Properties (Fields Applied install)
open Assign (indexKey)

structure Item where
  field : Bool
  label : Text
  deriving Repr, Lean.ToExpr

def Item.value (i : Item) : V := .primitive (.text i.label)

structure State where
  array : Object
  ctor : Object
  next : Nat

def entry : State :=
  ⟨withLength {prototype := some 2} 0 true,TargetSuper.constructor "C" 0 1 4,0⟩

def nextData (s : State) (e : Item) :=
  s.array.put (indexKey s.next) (.fresh e.value)

def nextArray (s : State) (e : Item) :=
  withLength (withLength (nextData s e) (s.next+1) true) (s.next+1) true

def nextClass (s : State) (e : Item) :=
  if e.field then install s.ctor (key "x") (.fresh (num (s.next+1))) else s.ctor

def add (s : State) (e : Item) : State := ⟨nextArray s e,nextClass s e,s.next+1⟩

def run : State → List Item → State
  | s,[] => s
  | s,e::es => run (add s e) es

def Writable (o : Object) : Prop :=
  o.extensible = true ∧
    ∀ d, o.own (key "x") = some d → d.configurable = true

structure Ready (s : State) : Prop where
  len : lengthOf s.array = some (s.next,true)
  openArray : s.array.extensible = true
  free : ∀ i, s.next ≤ i → i < maxLength → s.array.own (indexKey i) = none
  write : Writable s.ctor

theorem initial : Ready entry := by
  refine ⟨rfl,rfl,?_,rfl,?_⟩
  · intro i _ small
    change (withLength _ 0 true).own _ = _
    rw [Arrays.length_frame _ _ _ (Arrays.indexKey_not_length small)]
    rfl
  · intro d absent
    cases absent

theorem field_step {o : Object} (available : Writable o) (v : V) :
    Applied o (key "x") (Fields.full (.fresh v))
      (install o (key "x") (.fresh v)) ∧
    Writable (install o (key "x") (.fresh v)) := by
  have added : Applied o (key "x") (Fields.full (.fresh v))
      (install o (key "x") (.fresh v)) := by
    refine ⟨.fresh v,⟨rfl,?_⟩,rfl⟩
    cases h : o.own (key "x") with
    | none => exact ⟨available.1,rfl⟩
    | some d =>
      have free := available.2 d h
      cases d <;> exact ⟨.inl free,rfl⟩
  refine ⟨added,added.frame.2.1.trans available.1,?_⟩
  intro d here
  rw [Properties.install_own] at here
  cases here
  rfl

structure Step (s : State) (e : Item) : Prop where
  script : (ArrayEnds.insert 3 s.next s.next [e.value]).script =
    [.put 3 s.next e.value,.resize 3 (s.next+1)]
  returns : (ArrayEnds.insert 3 s.next s.next [e.value]).answer = num (s.next+1)
  fresh : s.array.own (indexKey s.next) = none
  writes : Arrays.defineSlot s.array s.next true (indexKey s.next) (.fresh e.value) =
    some (withLength (nextData s e) (s.next+1) true)
  present : (add s e).array.own (indexKey s.next) = some (.fresh e.value)
  preserves : ∀ i, i < s.next →
    (add s e).array.own (indexKey i) = s.array.own (indexKey i)
  field : e.field = true →
    Applied s.ctor (key "x") (Fields.full (.fresh (num (s.next+1)))) (add s e).ctor ∧
      (add s e).ctor.own (key "x") = some (.fresh (num (s.next+1)))
  block : e.field = false → (add s e).ctor = s.ctor
  ready : Ready (add s e)

variable {s : State} {e : Item}

theorem kept {i} (small : i < maxLength) (legal : s.next < maxLength)
    (diff : i ≠ s.next) :
    (add s e).array.own (indexKey i) = s.array.own (indexKey i) := by
  have ne : indexKey i ≠ indexKey s.next := fun eq =>
    diff (Arrays.indexKey_injective small legal eq)
  have idx := Arrays.indexKey_not_length small
  change (nextArray s e).own _ = _
  rw [nextArray,Arrays.length_frame _ _ _ idx,Arrays.length_frame _ _ _ idx,
    nextData,Object.own_put_other _ ne]

theorem step (ok : Ready s) (legal : s.next < maxLength) (e : Item) : Step s e := by
  have field := field_step ok.write (num (s.next+1))
  have idx := Arrays.indexKey_not_length legal
  refine ⟨ArrayEnds.push ..,rfl,ok.free _ (Nat.le_refl _) legal,
    Arrays.define_slot_iff.mpr (.inr ⟨_,Arrays.indexKey_parses legal,Nat.le_refl _,rfl,rfl⟩),
    ?_,fun i pre => kept (Nat.lt_trans pre legal) legal (Nat.ne_of_lt pre),?_,?_,?_⟩
  · change (nextArray s e).own _ = _
    rw [nextArray,Arrays.length_frame _ _ _ idx,Arrays.length_frame _ _ _ idx,
      nextData,Object.own_put]
  · intro yes
    change Applied _ _ _ (nextClass s e) ∧ (nextClass s e).own _ = _
    rw [nextClass,ite_eq_left yes]
    exact ⟨field.1,Properties.install_own ..⟩
  · intro no
    change nextClass s e = _
    rw [nextClass,no];rfl
  · refine ⟨Arrays.length_read _ _ legal,ok.openArray,?_,?_⟩
    · intro i ge small
      exact (kept small legal (Nat.ne_of_gt ge)).trans
        (ok.free _ (Nat.le_trans (Nat.le_succ _) ge) small)
    · change Writable (nextClass s e)
      rw [nextClass];split
      · exact field.2
      · exact ok.write

end Order

end JsProof.Test262.ClassLabels
