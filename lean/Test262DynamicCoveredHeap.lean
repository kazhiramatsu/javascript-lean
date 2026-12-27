import Test262DynamicActiveRequest

/-!
ECMA-262 §§10.2.2, 10.2.5, 13.3.5.1.1. The only constructible
candidate is a fresh, empty ordinary function from a comma expression.
Function and prototype use the shared object heap. The realm's indices
7 and 2 are Function.prototype and Object.prototype respectively.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicCovered
open Objects (ObjectId Object Heap Value Completion Outcome)
open DynamicActive.Intrinsic (key ascii realm noGetter)

abbrev Store := Heap Unit

/-- The entry values include a promise identity or an ordinary function
    object. Callable roles do not follow from an own prototype property. -/
inductive Candidate where
  | promise (id : Nat)
  | ordinary (id : ObjectId)
  deriving Repr, DecidableEq

def Candidate.isConstructor : Candidate → Bool
  | .promise _ => false
  | .ordinary _ => true

def fn (p : ObjectId) : Object :=
  { prototype := some 7
    properties := [(key "length",.data (.primitive (.number (.ofNat 0))) false false true),
      (key "name",.data (.primitive (.text [])) false false true),
      (key "prototype",.data (.object p) true false false)] }

def prototype (f : ObjectId) : Object :=
  { prototype := some 2
    properties := [(key "constructor",.data (.object f) true false true)] }

def instanceObject (p : ObjectId) : Object := {prototype := some p}

def create (h : Store) : ObjectId × Store :=
  let (id,t) := h.allocate (fn (h.nodes.length + 1))
  (id,(t.allocate (prototype id)).2)

/-- The empty ordinary body falls through. A normal completion of a
    base constructor uses the allocated this value as result. -/
def ordinary (h : Store) (id : ObjectId) : Option (Outcome Unit Objects.Value) := do
  let (.normal (.object p),t) ← Objects.get noGetter h id (key "prototype") (.object id) 1 | none
  let (i,u) := t.allocate (instanceObject p)
  return (.normal (.object i),u)

def construct (h : Store) (v : Candidate) : Option (Outcome Unit Objects.Value) :=
  if v.isConstructor then
    match v with
    | .ordinary id => ordinary h id
    | .promise _ => none
  else some (.typeError,h)

theorem promise_error (h : Store) (i : Nat) :
    construct h (.promise i) = some (.typeError,h) := rfl

theorem shape (h : Store) :
    (create h).2.node (create h).1 = some (fn (h.nodes.length+1)) ∧
    (create h).2.node (h.nodes.length+1) = some (prototype (create h).1) := by
  refine ⟨Heap.allocate_preserves (h.node_allocate _) _, ?_⟩
  let step := h.allocate (fn (h.nodes.length+1))
  have count : step.2.nodes.length = h.nodes.length+1 := by
    change (h.nodes ++ [_]).length = _
    rw [List.length_append]
    rfl
  have put := step.2.node_allocate (prototype step.1)
  change (step.2.allocate (prototype step.1)).2.node step.2.nodes.length = _ at put
  rw [count] at put
  exact put

theorem proto_get (h : Store) :
    Objects.Get noGetter (create h).2 (create h).1 (key "prototype") (.object (create h).1) 1
      (.normal (.object (h.nodes.length+1)),(create h).2) := by
  refine ⟨some ⟨_,.data (.object (h.nodes.length+1)) true false false⟩,
    .own (shape h).1 ?_,.data⟩
  rfl

structure Constructed (h : Store) (i : ObjectId) (t : Store) : Prop where
  ran : construct (create h).2 (.ordinary (create h).1) = some (.normal (.object i),t)
  fresh : (create h).2.node i = none
  allocated : t.node i = some (instanceObject (h.nodes.length+1))
  constructorCell : t.node (create h).1 = some (fn (h.nodes.length+1))
  backLink : t.node (h.nodes.length+1) = some (prototype (create h).1)
  retained : ∀ j o, h.node j = some o → t.node j = some o

def allocateInstance (h : Store) := (create h).2.allocate (instanceObject (h.nodes.length+1))

theorem instance_created (h : Store) :
    Constructed h (allocateInstance h).1 (allocateInstance h).2 := by
  refine ⟨?_,Heap.allocate_fresh ..,Heap.node_allocate ..,
    Heap.allocate_preserves (shape h).1 _, Heap.allocate_preserves (shape h).2 _, ?_⟩
  · change ordinary (create h).2 (create h).1 = _
    rw [ordinary, Objects.get_iff.mp (proto_get h)]
    rfl
  · intro j o present
    exact Heap.allocate_preserves (Heap.allocate_preserves (Heap.allocate_preserves present _) _) _

end JsProof.Test262.DynamicCovered
