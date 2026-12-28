import ObjectBoundLength
import ObjectDefineOwn
import ObjectAssignPlan
import ObjectOutcomeTrace

/-! ECMA-262 (2025) §§10.2.9–10, 10.4.1.3 and 20.2.3.2.
The input is already callable and has ordinary internal property methods.
The projection allocates its fresh wrapper before reading length. A
getter may change the heap and throw. The new wrapper remains private
until both observable metadata fields have been initialized. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.BoundMetadata
open BoundProperties (info lengthKey nameKey)
open Outcome (after Follows)
variable {S : Type}

def shell (target : Object) : Object := {prototype := target.prototype}

def setInfo (h : Heap S) (id : ObjectId) (k : Key) (v : Value) : Option (Heap S) := do
  let o ← h.node id
  match o.own k with
  | some _ => none
  | none =>
    let u ← Properties.define o k (.full (info v))
    return h.setNode id u

def SetInfo (h : Heap S) (id : ObjectId) (k : Key) (v : Value) (t : Heap S) : Prop :=
  ∃ o u, h.node id = some o ∧ o.own k = none ∧
    Properties.Applied o k (.full (info v)) u ∧ t = h.setNode id u

theorem set_iff {h t : Heap S} {id : ObjectId} {k : Key} {v : Value} :
    setInfo h id k v = some t ↔ SetInfo h id k v t := by
  unfold setInfo
  constructor
  · intro ok
    obtain ⟨o,found,next⟩ := Assign.bind_some_iff.mp ok
    cases old : o.own k <;> rw [old] at next
    · obtain ⟨u,applied,eq⟩ := Assign.bind_some_iff.mp next
      cases eq
      exact ⟨o,u,found,old,Properties.define_iff.mp applied,rfl⟩
    · cases next
  · rintro ⟨o,u,found,missing,applied,rfl⟩
    refine Assign.bind_some_iff.mpr ⟨o,found,?_⟩
    rw [missing]
    exact Assign.bind_some_iff.mpr ⟨u,Properties.define_iff.mpr applied,rfl⟩

theorem installed {h t : Heap S} {id : ObjectId} {k : Key} {v : Value}
    (ok : SetInfo h id k v t) : ∃ u, t.node id = some u ∧
      u.own k = some (.data v false false true) ∧ t.extra = h.extra ∧
      ∀ j, j ≠ id → t.node j = h.node j := by
  obtain ⟨o,u,found,absent,applied,rfl⟩ := ok
  obtain ⟨_,_,rfl⟩ := (Properties.create_iff absent).mp (Properties.define_iff.mpr applied)
  exact ⟨_,Heap.node_setNode found _,Object.own_put _ _ _,rfl,fun _ ne =>
    Heap.node_setNode_other _ ne _⟩

def readLength (call : Calls S) (target : ObjectId) (o : Object) (h : Heap S) :=
  match o.own lengthKey with
  | none => some (Objects.Completion.normal Value.undef,h)
  | some _ => get call h target lengthKey (.object target) h.nodes.length

def LengthRead (call : Calls S) (target : ObjectId) (o : Object) (h : Heap S)
    (out : Outcome S Value) : Prop :=
  match o.own lengthKey with
  | none => out = (.normal .undef,h)
  | some _ => Get call h target lengthKey (.object target) h.nodes.length out

theorem length_iff {call : Calls S} {target : ObjectId} {o : Object} {h : Heap S}
    {out : Outcome S Value} :
    readLength call target o h = some out ↔ LengthRead call target o h out := by
  unfold readLength LengthRead
  cases o.own lengthKey with
  | none => exact ⟨fun eq => (Option.some.inj eq).symm,fun eq => congrArg some eq.symm⟩
  | some => exact Objects.get_iff.symm

def lengthValue (args : Nat) (value : Value) : Value := .primitive (.number (arity args value))
def nameValue (value : Value) : Value := .primitive (.text (label value))

def finish (id : ObjectId) (v : Value) (h : Heap S) : Option (Outcome S ObjectId) := do
  if (label v).length ≤ 9007199254740991 then
    let t ← setInfo h id nameKey (nameValue v)
    return (.normal id,t)
  else none

def bind (call : Calls S) (target : ObjectId) (captured : Nat) (h : Heap S) :
    Option (Outcome S ObjectId) := do
  let o ← h.node target
  let (id,s) := h.allocate (shell o)
  after (readLength call target o s) fun x a => do
    let b ← setInfo a id lengthKey (lengthValue captured x)
    after (get call b target nameKey (.object target) b.nodes.length) (finish id)

def Named (id : ObjectId) (v : Value) (h : Heap S) (out : Outcome S ObjectId) : Prop :=
  (label v).length ≤ 9007199254740991 ∧ ∃ t,
    SetInfo h id nameKey (nameValue v) t ∧ out = (.normal id,t)

def Bound (call : Calls S) (target : ObjectId) (captured : Nat) (h : Heap S) (out : Outcome S ObjectId) :=
  ∃ o, h.node target = some o ∧
    let (id,s) := h.allocate (shell o)
    Follows (LengthRead call target o s) (fun x a result =>
      ∃ b, SetInfo a id lengthKey (lengthValue captured x) b ∧
        Follows (Get call b target nameKey (.object target) b.nodes.length)
          (Named id) result) out

end JsProof.Objects.BoundMetadata
