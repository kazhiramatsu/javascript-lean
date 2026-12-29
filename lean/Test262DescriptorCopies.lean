import Test262DescriptorOperations
import ObjectArraySearchProbe

/-!
Snapshots of ordinary own properties allocate new descriptor objects.
The applicable field reads are own data reads, including get and set.
Neither accessor is invoked by reading its identity from the copy.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorCopies
open Objects
open Objects.Properties (Field)
open DescriptorScripts (attributes)

variable {S : Type}

structure Copy (S : Type) where
  source : Descriptor
  id : ObjectId
  heap : Heap S

def save (h : Heap S) (id : ObjectId) (k : Key) : Option (Copy S) := do
  let o ← h.node id
  let d ← o.own k
  let (j,t) := h.allocate (attributes d)
  return ⟨d,j,t⟩

def Saved (h : Heap S) (id : ObjectId) (k : Key) (a : Copy S) : Prop :=
  ∃ o, h.node id = some o ∧ o.own k = some a.source ∧
    h.allocate (attributes a.source) = (a.id,a.heap) ∧ h.node a.id = none ∧
    a.heap.node a.id = some (attributes a.source) ∧
    ∀ j before, h.node j = some before → a.heap.node j = some before

theorem save_iff {h : Heap S} {id k a} : save h id k = some a ↔ Saved h id k a := by
  constructor
  · intro ok
    unfold save at ok
    obtain ⟨o,node,step⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨d,own,done⟩ := Assign.bind_some_iff.mp step
    cases done
    exact ⟨o,node,own,rfl,h.allocate_fresh (attributes d),h.node_allocate (attributes d),
      fun _ _ hit => Heap.allocate_preserves hit (attributes d)⟩
  · rintro ⟨o,node,own,fresh,_⟩
    unfold save
    rw [node]
    change ((o.own k).bind _) = _
    rw [own]
    change some (Copy.mk a.source (h.allocate (attributes a.source)).1 (h.allocate (attributes a.source)).2) = _
    rw [fresh]

def field (o : Object) (f : Field) : Option Objects.Value :=
  match o.own f.key with
  | some (.data x ..) => some x
  | _ => none

inductive Mode where
  | strict | loose
  deriving Repr, Lean.ToExpr

-- The loose path only compares same-type references or Booleans.
def allowed : Objects.Value → Objects.Value → Bool
  | .object _,.object _ | .primitive (.flag _),.primitive (.flag _) => true
  | _,_ => false

def test (mode : Mode) (a b : Object) (f : Field) : Option Bool := do
  let x ← field a f
  let y ← field b f
  match mode with
  | .loose => guard (allowed x y)
  | .strict => pure ()
  return ArraySearch.equal .indexOf x y

def compare (mode : Mode) (a b : Object) : List Field → Option Bool
  | [] => some true
  | f::fs => do
    if ← test mode a b f then compare mode a b fs else return false

inductive Compared (mode : Mode) (a b : Object) : List Field → Bool → Prop where
  | done : Compared mode a b [] true
  | miss : test mode a b f = some false → Compared mode a b (f::fs) false
  | next : test mode a b f = some true → Compared mode a b fs result →
      Compared mode a b (f::fs) result

theorem compare_iff {mode a b fs result} :
    compare mode a b fs = some result ↔ Compared mode a b fs result := by
  constructor
  · intro ok
    induction fs with
    | nil => cases ok; exact .done
    | cons f fs ih =>
      rw [compare] at ok
      obtain ⟨r,seen,rest⟩ := Assign.bind_some_iff.mp ok
      cases r with
      | true => exact .next seen (ih rest)
      | false => cases rest; exact .miss seen
  · intro steps
    induction steps with
    | done => rfl
    | miss miss => rw [compare,miss]; rfl
    | next hit _ ih => rw [compare,hit]; exact ih

theorem Compared.each {mode a b fs} (ok : Compared mode a b fs true) :
    ∀ f ∈ fs, test mode a b f = some true := by
  induction fs with
  | nil => intro f h; cases h
  | cons f fs ih =>
    cases ok with
    | next head tail =>
      intro k h
      cases h with
      | head => exact head
      | tail _ mem => exact ih tail _ mem

end JsProof.Test262.DescriptorCopies
