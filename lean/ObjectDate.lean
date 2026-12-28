import ObjectModel

/-!
ECMA-262 (2025) §21.4. A present [[DateValue]] containing NaN
passes the slot test. Only absence fails. For every continuation, including
one that coerces arguments or runs user code, failure returns before any
of those effects. The successful continuation receives the captured value.
Epoch.clip operates on integral millisecond inputs.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Dates

inductive Epoch where
  | invalid
  | finite (millis : Int)
  deriving Repr, DecidableEq, Lean.ToExpr

def limit : Int := 8640000000000000

def Epoch.clip (n : Int) : Epoch :=
  if -limit ≤ n ∧ n ≤ limit then .finite n else .invalid

def Epoch.Valid : Epoch → Prop
  | .invalid => True
  | .finite n => -limit ≤ n ∧ n ≤ limit

theorem Epoch.clipped (n : Int) : (Epoch.clip n).Valid := by
  unfold clip
  split
  · assumption
  · trivial

structure World (S : Type) where
  heap : Heap S
  internal : ObjectId → Option Epoch

variable {S A : Type}

namespace World

def push (w : World S) (o : Object) (slot : Option Epoch) : World S where
  heap := (w.heap.allocate o).2
  internal j := if j = w.heap.nodes.length then slot else w.internal j

def extendsHeap (w t : World S) : Prop :=
  t.heap.extra = w.heap.extra ∧ ∀ i o, w.heap.node i = some o →
    t.heap.node i = some o ∧ t.internal i = w.internal i

theorem refl (w : World S) : w.extendsHeap w := ⟨rfl,fun _ _ h => ⟨h,rfl⟩⟩

theorem append {w u t : World S} (pre : w.extendsHeap u) (post : u.extendsHeap t) :
    w.extendsHeap t := by
  refine ⟨post.1.trans pre.1,?_⟩
  intro i o node
  obtain ⟨mid,b⟩ := pre.2 i o node
  obtain ⟨out,c⟩ := post.2 i o mid
  exact ⟨out,c.trans b⟩

theorem pushed (w : World S) (o : Object) (v : Option Epoch) :
    let i := w.heap.nodes.length
    w.heap.node i = none ∧ (w.push o v).heap.node i = some o ∧
    (w.push o v).internal i = v ∧ w.extendsHeap (w.push o v) := by
  refine ⟨w.heap.allocate_fresh o,w.heap.node_allocate o,?_,rfl,?_⟩
  · change (if w.heap.nodes.length = w.heap.nodes.length then v else _) = _
    rw [ite_eq_left rfl]
  · intro i old node
    refine ⟨Heap.allocate_preserves node _,?_⟩
    change (if i = w.heap.nodes.length then v else _) = _
    rw [ite_eq_right (Nat.ne_of_lt (Heap.node_lt node))]

def slot (w : World S) : Value → Option (ObjectId × Epoch)
  | .object i => (w.internal i).map (i,·)
  | _ => none

end World

abbrev Step (S A : Type) := Option (Completion A × World S)
abbrev Body (S A : Type) := ObjectId → Epoch → List Value → World S → Step S A

def enter (w : World S) (self : Value) (args : List Value) (k : Body S A) : Step S A :=
  match w.slot self with
  | some (i,epoch) => k i epoch args w
  | none => some (.typeError,w)

variable {w : World S} {self : Value} {i : ObjectId} {epoch : Epoch}

theorem accepted (present : w.internal i = some epoch) (args : List Value) (k : Body S A) :
    enter w (.object i) args k = k i epoch args w := by
  rw [enter,World.slot,present]
  rfl

theorem rejected_iff (args : List Value) :
    (∀ k : Body S A, enter w self args k = some (.typeError,w)) ↔ w.slot self = none := by
  constructor
  · intro all
    cases hit : w.slot self with
    | none => rfl
    | some pair =>
      have no := all (fun _ _ _ _ => none)
      rw [enter,hit] at no
      cases pair
      cases no
  · intro no k
    rw [enter,no]

end JsProof.Objects.Dates
