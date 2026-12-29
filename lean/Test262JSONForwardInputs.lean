import Test262JSONForwardWrite
import Test262JSONLive
import ObjectIteratorIndexedDrain

/-! Closed replacement literals. The loop source is an ordinary dense
Array and each object in it is allocated exactly once. An indexed
iterator drains the array, including the final done result. No callback
can escape or mutate the loop's private iterator or the source array. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONForwardInputs
open Objects
open Values (Text)
open GeneratorMeta (V Store ascii num)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)
open Objects.Iteration

inductive Seed where
  | number (n : Nat)
  | text (s : Text)
  | array (item : Text)
  | record (k v : Text)
  deriving Repr, Lean.ToExpr

def Seed.build (s : Store) : Seed → V × Store
  | .number n => (num n,s)
  | .text units => (.primitive (.text units),s)
  | .array item =>
    let (id,t) := s.allocate (Arrays.build (some 1) 1 [some (.primitive (.text item))])
    (.object id,t)
  | .record k v =>
    let (id,t) := s.allocate (Reviver.create 0 (.string k) (.primitive (.text v)))
    (.object id,t)

def values (h : Store) : List Seed → List V × Store
  | [] => ([],h)
  | seed::rest =>
    let (v,t) := seed.build h
    let (vs,u) := values t rest
    (v::vs,u)

structure Capture where
  heap : Store
  array : ObjectId
  choices : List V
  deriving Repr, Lean.ToExpr

def setup (xs : List Seed) : Capture :=
  let (vs,t) := values ModuleJSON.Data.initial xs
  let (id,h) := t.allocate (Arrays.build (some 1) vs.length (vs.map some))
  ⟨h,id,vs⟩

def iterator (base : Capture) : Indexed.World Unit :=
  Indexed.start base.heap base.array .value

def ready (base : Capture) : Bool :=
  match Indexed.collect (Indexed.plain ⟨0,1⟩) 257 (iterator base) with
  | some (items,_) => decide (items = base.choices)
  | none => false

def Ready (base : Capture) : Prop :=
  ∃ after, Indexed.Collected (Indexed.plain ⟨0,1⟩) (iterator base) base.choices after ∧
    base.choices.length < 257

theorem drained {base} (ok : ready base = true) : Ready base := by
  unfold ready at ok
  cases result : Indexed.collect (Indexed.plain ⟨0,1⟩) 257 (iterator base) with
  | none => rw [result] at ok; cases ok
  | some answer =>
    obtain ⟨vs,t⟩ := answer
    rw [result] at ok
    have equal : vs = base.choices := of_decide_eq_true ok
    subst vs
    exact ⟨_,Indexed.collected result⟩

theorem dense {base : Capture} (h : Ready base) :
    Arrays.literal (some 1) (base.choices.map some) =
      some (Arrays.build (some 1) base.choices.length (base.choices.map some)) := by
  obtain ⟨_,_,size⟩ := h
  rw [Arrays.literal,List.length_map,ite_eq_left (Nat.le_trans (Nat.le_of_lt size) (by decide))]

def stable : List Object → List Object → Bool
  | [],_ => true
  | _::_,[] => false
  | x::xs,y::ys => decide (x = y) && stable xs ys

theorem preserved {S : Type} {a : Store} {b : Heap S} (ok : stable a.nodes b.nodes = true) :
    ∀ i obj, a.node i = some obj → b.node i = some obj := by
  obtain ⟨left,_⟩ := a
  obtain ⟨right,extra⟩ := b
  induction left generalizing right with
  | nil => intro i obj hit; cases i <;> cases hit
  | cons x xs ih =>
    cases right with
    | nil => cases ok
    | cons y ys =>
      obtain ⟨same,more⟩ := Bool.and_eq_true_iff.mp ok
      have eq : x = y := of_decide_eq_true same
      subst y
      intro i obj hit
      cases i with
      | zero => exact hit
      | succ i => exact ih ys more i obj hit

def insert (atIndex : Nat) (xs more : List Text) := xs.take atIndex ++ more ++ xs.drop atIndex

def queue (base : Capture) (input : V) (labels : List Text) (atIndex : Nat) : Option (List Text) :=
  match input with
  | .object i => do
    let o ← base.heap.node i
    let keys := JSONReviver.collect o o.ownKeys
    return insert atIndex labels keys
  | .primitive .null => none
  | _ => some labels

theorem keys_inserted {base input labels start out}
    (ok : queue base (.object input) labels start = some out) :
    ∃ o, ∃ keys : List Text, base.heap.node input = some o ∧
      keys.map (fun k => Objects.Value.primitive (.text k)) =
        o.ownKeys.filterMap (Enumerate.visible o) ∧
      out = labels.take start ++ keys ++ labels.drop start := by
  rw [queue] at ok
  obtain ⟨o,hit,ok⟩ := bind_some_iff.mp ok
  cases ok
  exact ⟨o,_,hit,JSONReviver.collected _ _,rfl⟩

end JsProof.Test262.JSONForwardInputs
