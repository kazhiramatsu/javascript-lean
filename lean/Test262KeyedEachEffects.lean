import Test262KeyedEachArrays

/-!
Log records are ordinary objects with fresh data properties. Rotation
of expected values is an actual array mutation. Each conditional edit
uses the keyed method of the selected receiver, which may be either the
outer map binding or the callback's third argument.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedEach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open KeyedTable (Brand Binding Leaf)
open Keyed (Entry)

def pair (f : Frame) : Object :=
  let o := KeyedTable.object.put (key "value") (.fresh f.value)
  o.put (key "key") (.fresh f.key)

def triple (f : Frame) : Object :=
  (pair f).put (key "thisArg") (.fresh (.object f.owner))

def allocate (s : State) (o : Object) : V × State :=
  let (v,t) := KeyedTable.make s.store o
  (v,s.update t)

def record (s : State) (f : Frame) : Log → V × State
  | .receiver => (f.self,s)
  | .value => (f.value,s)
  | .pair => allocate s (pair f)
  | .triple => allocate s (triple f)

def Log.name : Log → String
  | .receiver => "_this"
  | _ => "results"

def append (s : State) (f : Frame) (log : Log) : Option State := do
  let (v,t) := record s f log
  let (_,u) ← editArray t log.name .push [v]
  return u

def Appended (s : State) (f : Frame) (log : Log) (u : State) :=
  ∃ v t n, record s f log = (v,t) ∧ EditedArray t log.name .push [v] n u

def expected (s : State) (f : Frame) : Expect → Option (V × State)
  | .shift => editArray s "expects" .shift []
  | .localVar => do return (← f.localValue,s)
  | .undef => some (.undef,s)
  | .outer x => do return (← s.get x,s)

def ExpectedValue (s : State) (f : Frame) (v : V) (t : State) : Expect → Prop
  | .shift => EditedArray s "expects" .shift [] v t
  | .localVar => f.localValue = some v ∧ t = s
  | .undef => v = .undef ∧ t = s
  | .outer x => s.get x = some v ∧ t = s

def condition (s : State) (f : Frame) (test : When) (cmp : Datum) : Option Bool := do
  let value := match test with
    | .count => (s.count "count").map fun n => Value.primitive (.number (.ofNat n))
    | .value => some f.value
  return ObjectBox.strict (← value) (.primitive cmp)

def receiver (s : State) (f : Frame) : Target → Option ObjectId
  | .param => some f.owner
  | .external => KeyedTable.bound s.store "map"

def updates (f : Frame) (s : State) : List Edit → Option State
  | [] => some s
  | op::ops => do
    let i ← receiver s f op.target
    let (.normal _,t) ← KeyedTable.call s.store i op.call | none
    updates f (s.update t) ops

inductive Updates (f : Frame) : State → List Edit → State → Prop
  | nil : Updates f s [] s
  | step : receiver s f op.target = some i → KeyedTable.Called s.store i op.call (.normal v) t →
      Updates f (s.update t) remaining z → Updates f s (op::remaining) z

def branch (s : State) (f : Frame) (test : When) (cmp : Datum) (ops : List Edit) :
    Option State := do
  let cond ← condition s f test cmp
  if cond then updates f s ops else return s

def Branch (s : State) (f : Frame) (test : When) (cmp : Datum) (ops : List Edit) (z : State) :=
  (condition s f test cmp = some true ∧ Updates f s ops z) ∨
  (condition s f test cmp = some false ∧ z = s)

variable {s t u : State} {f : Frame} {log : Log} {v : V}
  {expectedRef : Expect} {ops : List Edit} {test : When} {cmp : Datum}

theorem pair_data (f : Frame) : (pair f).own (key "value") = some (.fresh f.value) ∧
    (pair f).own (key "key") = some (.fresh f.key) ∧
    (triple f).own (key "thisArg") = some (.fresh (.object f.owner)) := by
  exact ⟨rfl,rfl,rfl⟩

theorem append_iff : append s f log = some t ↔ Appended s f log t := by
  unfold append Appended
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,edited,done⟩ := unpack ok
    cases done
    exact ⟨_,_,_,rfl,editArray_iff.mp edited⟩
  · rintro ⟨v,u,n,made,edited⟩
    rw [made]
    exact repack (editArray_iff.mpr edited) rfl

theorem expected_iff : expected s f expectedRef = some (v,t) ↔ ExpectedValue s f v t expectedRef := by
  cases expectedRef with
  | shift => exact editArray_iff
  | undef => constructor <;> first | rintro ⟨rfl,rfl⟩;rfl | intro ok;cases ok;exact ⟨rfl,rfl⟩
  | _ =>
    constructor
    · intro ok
      obtain ⟨_,value,done⟩ := unpack ok
      cases done;exact ⟨value,rfl⟩
    · rintro ⟨value,rfl⟩;exact repack value rfl

theorem updates_iff : updates f s ops = some t ↔ Updates f s ops t := by
  constructor
  · intro ok
    induction ops generalizing s with
    | nil => cases ok;exact .nil
    | cons _ _ ih =>
      obtain ⟨_,ref,ok⟩ := unpack ok
      obtain ⟨⟨out,_⟩,call,ok⟩ := unpack ok
      cases out with
      | normal _ => exact .step ref (KeyedTable.call_iff.mp call) (ih ok)
      | _ => cases ok
  · intro ok
    induction ok with
    | nil => rfl
    | step ref call _ more => exact repack ref (repack (KeyedTable.call_iff.mpr call) more)

theorem branch_iff : branch s f test cmp ops = some t ↔ Branch s f test cmp ops t := by
  constructor
  · intro ok
    obtain ⟨cond,check,ok⟩ := unpack ok
    cases cond with
    | false => cases ok;exact Or.inr ⟨check,rfl⟩
    | true => exact Or.inl ⟨check,updates_iff.mp ok⟩
  · rintro (⟨check,taken⟩|⟨check,rfl⟩)
    · exact repack check (updates_iff.mpr taken)
    · exact repack check rfl
end JsProof.Test262.KeyedEach
