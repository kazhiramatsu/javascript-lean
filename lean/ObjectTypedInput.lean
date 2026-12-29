import ObjectTypedStaticLaws
import ObjectConstructorRealm

/-!
ECMA-262 2025 23.2.5.1, branch 6.b.iv, entered after classifying
the argument as an object other than a typed array or ArrayBuffer.
NewTarget is an intrinsic concrete constructor with an object prototype.
Allocate the instance before GetMethod. The preexisting static machine
already implements source selection, IteratorToList and unmapped writes.
Replace the static build step by internal buffer allocation without
any user constructor call. Unsupported allocation returns none.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.ObjectInput
open Values

open Static (Frame End Route Phase)
open Assignment.Closing (Hooks)
open ConstructorRealm (Created)
variable {S : Type}

structure Ops (S : Type) where
  hooks : Hooks S
  length : Heap S → ObjectId → Option (Outcome S Nat)
  put : Heap S → ObjectId → Nat → Value → Option (Outcome S Unit)
  attach : S → Witness → Option S

def prototype (ops : Ops S) (h : Heap S) : ConstructorRealm.Ops S :=
  ⟨ops.hooks.call,fun _ => none,h.nodes.length⟩

def shared (ops : Ops S) : Static.Ops S where
  hooks := ops.hooks
  constructor := fun _ _ => false
  construct := fun _ _ _ => none
  slots := fun _ _ => none
  load := fun _ _ => .detached
  length := ops.length
  put := ops.put

-- .ofItems disables the mapper in Static.action. Its entry frame
-- cannot be reached from here. No value is obtained from this list.
def context : Static.Context := ⟨.undef,.ofItems []⟩

def record (e : Element) (i : ObjectId) (n : Nat) (h : Heap S) : Witness :=
  ⟨i,⟨e,h.nodes.length,0,some n⟩,.live (n*e.bytes)⟩

theorem length (e : Element) (i : ObjectId) (n : Nat) (h : Heap S) :
    (record e i n h).length = some n := by
  apply live_length
  exact ⟨Nat.zero_le _,by change 0 + _ ≤ _;rw [Nat.zero_add];exact Nat.le_refl _⟩

def allocated (h : Heap S) (extra : S) : Heap S := {(h.allocate {}).2 with extra}

def build (ops : Ops S) (e : Element) (i : ObjectId) (h : Heap S) (r : Route) :
    Option (Frame × Heap S) := do
  guard (r.size ≤ ArraySearch.limit)
  let state ← ops.attach h.extra (record e i r.size h)
  return (.poll i 0 r,allocated h state)

def Built (ops : Ops S) (e : Element) (i : ObjectId) (h : Heap S) (r : Route)
    (t : Heap S) (q : Frame) :=
  r.size ≤ ArraySearch.limit ∧ (record e i r.size h).length = some r.size ∧
  h.node h.nodes.length = none ∧ t.node h.nodes.length = some {} ∧
  ∃ s, ops.attach h.extra (record e i r.size h) = some s ∧
    t = allocated h s ∧ q = .poll i 0 r

variable {ops : Ops S} {e : Element} {i : ObjectId} {h t : Heap S} {r : Route}
  {p q : Frame} {out : End S} {n : Nat}

private theorem guarded {P : Prop} [Decidable P] (yes : P) :
    (guard P : Option Unit) = some () := by
  unfold guard;rw [ite_eq_left yes];rfl

theorem build_iff : build ops e i h r = some (q,t) ↔ Built ops e i h r t q := by
  constructor
  · intro ok
    by_cases size : r.size ≤ ArraySearch.limit
    · cases attached : ops.attach h.extra (record e i r.size h) with
      | none => rw [build,attached,guarded size] at ok;cases ok
      | some extra =>
        rw [build,attached,guarded size] at ok
        cases ok
        exact ⟨size,length _ _ _ _,h.allocate_fresh {},h.node_allocate {},_,attached,rfl,rfl⟩
    · unfold build at ok
      rw [show (guard (r.size ≤ ArraySearch.limit) : Option Unit) = none by
        unfold guard;rw [ite_eq_right size];rfl] at ok
      cases ok
  · rintro ⟨size,_,_,_,_,attached,rfl,rfl⟩
    rw [build,attached,guarded size];rfl

def tick (ops : Ops S) (e : Element) (i : ObjectId) (h : Heap S) :
    Frame → Option (Frame × Heap S)
  | .build r => build ops e i h r
  | .start | .validate .. => none
  | p => Static.tick context (shared ops) h p

def Step (ops : Ops S) (e : Element) (i : ObjectId) (h : Heap S) (p : Frame)
    (t : Heap S) (q : Frame) :=
  match p with
  | .build r => Built ops e i h r t q
  | .start | .validate .. => False
  | p => Static.Step context (shared ops) h p t q

theorem tick_iff : tick ops e i h p = some (q,t) ↔ Step ops e i h p t q := by
  cases p with
  | build => exact build_iff
  | start | validate => exact ⟨(fun bad => by cases bad),False.elim⟩
  | _ => exact Static.tick_iff

end JsProof.Objects.TypedArrays.ObjectInput
