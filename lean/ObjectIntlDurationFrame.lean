import ObjectIntlDurationAssignments

/-!
Expose the heap effects of negatedDuration. Copy seven own enumerable
properties, enumerate the new object's keys once, then run the ordered
Get, arithmetic, Set chain on that copy. All prior nodes survive.
The result used by the next operation is the very object that was edited.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration
open Values
open Digits.Access (literal Walk walk plain)
open ResultTable (Readable factory)
open JsProof.Test262
variable {h t : Store} {i : ObjectId} {p : Parts}

structure Keeps (h t : Store) : Prop where
  nodes : ∀ {i o}, h.node i = some o → t.node i = some o

theorem Keeps.trans (a : Keeps h t) {z} (b : Keeps t z) : Keeps h z :=
  ⟨fun node => b.nodes (a.nodes node)⟩

theorem added (h : Store) (p : Parts) : Keeps h (extend h (p.bag false)) :=
  ⟨fun node => Heap.allocate_preserves node _⟩

theorem Chain.untouched {call x y ks} (steps : Chain call x y i h ks t)
    (j : ObjectId) (other : j ≠ i) : t.node j = h.node j := by
  induction steps with
  | done => rfl
  | next change _ ih => exact ih.trans (change.kept j other)

theorem old {h t : Store} (outside : ∀ j, j ≠ h.nodes.length → t.node j = h.node j) :
    Keeps h t := by
  constructor
  intro j o node
  exact (outside j (Nat.ne_of_lt (Heap.node_lt node))).trans node

def bagOrder := sequence.map Axis.name
def Spread (h : Store) (i : ObjectId) (p : Parts) :=
  let o := literal (p.bag false)
  h.node i = some o ∧ o.ownKeys = labels.map Key.string ∧
    (∀ k ∈ sequence, o.own (Options.field k.name) = some (.fresh (p.value false k))) ∧
    ∀ call, Walk call h i o bagOrder

theorem spread (root : h.node 0 = some {}) (before : h.node i = some (literal (p.bag false))) :
    Spread h i p :=
  ⟨before,by rw [descriptor,ordered.keys],(fun _ mem => property p false mem),fun call => walk call root before (plain _) _⟩

def keyNames := labels.map Enumerate.spelling

theorem listed {out : Store} {j}
    (made : Enumerate.Created factory h keyNames j out) : Readable out j keyNames := by
  obtain ⟨o,node,actual⟩ := made.shape
  have size : keyNames.length ≤ Arrays.maxLength := by decide
  rw [Arrays.literal,List.length_map,ite_eq_left size] at actual
  cases actual
  exact Iteration.Indexed.Literal.dense _ node size

structure Flip (call : Calls Unit) (p : Parts) (h : Store) (i : ObjectId) (t : Store) : Prop where
  source : Spread h i p
  brandNew : h.node h.nodes.length = none
  keys : let copy := extend h (p.bag false)
    ∃ a j, Enumerate.Enumerates (Enumerate.ordinary factory call Assign.noBox) copy
      (.enumerable .keys) (.object h.nodes.length) a ∧
      a.result = .normal j ∧ Readable a.heap j keyNames ∧
      Chain call (p.value false) (p.value true) h.nodes.length a.heap sequence t
  normalized : ∀ k ∈ sequence,
    JSONDecimal.Adds (Number.ofNat (p.read k)).negate (.ofNat 0) (flipped (p.read k))
  result : t.node h.nodes.length = some (literal (p.bag true))
  kept : Keeps h t

theorem reverse (call : Calls Unit) (root : h.node 0 = some {}) (precise : Precise p)
    (before : h.node i = some (literal (p.bag false))) : ∃ t, Flip call p h i t := by
  have fresh : (extend h (p.bag false)).node h.nodes.length = some (literal (p.bag false)) :=
    h.node_allocate _
  obtain ⟨a,j,method,valid,made⟩ := enumerate fresh call
  obtain ⟨t,steps,node⟩ := (reversal p).execute call (made.preserves fresh)
  refine ⟨t,spread root before,h.allocate_fresh {},
    ⟨a,j,method,valid,listed made,steps⟩,fun k _ => (precise k).flips,node,?_⟩
  constructor
  intro q o hit
  rw [steps.untouched q (Nat.ne_of_lt (Heap.node_lt hit))]
  exact made.preserves ((added h p).nodes hit)

end JsProof.Objects.Intl.Duration
