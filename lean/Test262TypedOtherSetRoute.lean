import Test262TypedArrayWritePath
import ObjectDefineOwn

/-!
ECMA-262 (2025), §§10.4.5.6 and 10.1.9.2. The target and receiver are
distinct objects. Only the receiver may change. The fragment admits
effect-free GetOwnProperty on receivers and normal Boolean completions
of their DefineOwnProperty. It is the receiver's kind that decides how
a definition is performed. For a target miss neither operation runs.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOtherSet
open Values Objects

open TypedArrayIndex (Snapshot Valid Classified)
open Properties (Fields)
structure Receiver (S : Type) where
  own : S → Option Descriptor
  define : S → Fields → Option (Bool × S)

def create (v : Objects.Value) := Fields.full (.fresh v)
def update (v : Objects.Value) : Fields := {value := some v}

inductive Action where
  | skip | deny | create | update
  deriving Repr, DecidableEq

def action : Option Descriptor → Action
  | none => .create
  | some (.data _ true ..) => .update
  | _ => .deny

variable {S : Type}

def perform (r : Receiver S) (s : S) (v : Objects.Value) : Action → Option (Bool × S)
  | .skip => some (true,s)
  | .deny => some (false,s)
  | .create => r.define s (create v)
  | .update => r.define s (update v)

def select (a : Snapshot) (n : Number) (r : Receiver S) (s : S) :=
  match a.descriptor n with
  | none => Action.skip
  | some _ => action (r.own s)

inductive Selected (a : Snapshot) (n : Number) (r : Receiver S) (s : S) : Action → Prop where
  | skip : (∀ i, ¬ Valid a.record n i) → Selected a n r s .skip
  | data : Valid a.record n i → r.own s = d → Selected a n r s (action d)

variable {a : Snapshot} {n : Number} {r : Receiver S} {s : S} {mode : Action}

theorem selected_iff : select a n r s = mode ↔ Selected a n r s mode := by
  constructor
  · intro eq
    subst mode
    rw [select]
    cases present : a.descriptor n with
    | none => exact .skip (TypedArrayIndex.absent_iff.mp present)
    | some d =>
      obtain ⟨_,inside,_⟩ := TypedArrayIndex.descriptor_iff.mp present
      exact .data inside rfl
  · intro selected
    rw [select]
    cases selected with
    | skip absent => rw [TypedArrayIndex.absent_iff.mpr absent]
    | @data i d valid hit =>
      have present : a.descriptor n = some (.fresh (a.value i)) :=
        TypedArrayIndex.descriptor_iff.mpr ⟨i,valid,rfl⟩
      rw [present,hit]

structure Routed (a : Snapshot) (k : Key) (n : Number) (id : ObjectId)
    (v : Objects.Value) (r : Receiver S) (s : S)
    (mode : Action) (ok : Bool) (t : S) : Prop where
  classified : Classified k (.numeric n)
  different : id ≠ a.record.id
  chosen : Selected a n r s mode
  result : perform r s v mode = some (ok,t)

theorem Routed.unique {k : Key} {id : ObjectId} {v : Objects.Value}
    {m m' : Action} {yes yes' : Bool} {t t' : S}
    (left : Routed a k n id v r s m yes t) (right : Routed a k n id v r s m' yes' t') :
    m = m' ∧ yes = yes' ∧ t = t' := by
  have eq := (selected_iff.mpr left.chosen).symm.trans (selected_iff.mpr right.chosen)
  subst m'
  have both := Option.some.inj (left.result.symm.trans right.result)
  cases both
  exact ⟨rfl,rfl,rfl⟩

/-- A canonical target miss agrees with the shared [[Set]] as well,
for every hook, including one that would mutate or throw. -/
theorem miss {k : Key} {id : ObjectId} (tag : Classified k (.numeric n))
    (dest : id ≠ a.record.id) (absent : ∀ i, ¬ Valid a.record n i)
    (value : Objects.Value) (hook : TypedArrayWrite.Primitive S) (call : Calls S) (h : Heap S) :
    TypedArrayWrite.setIndexed hook call (TypedArrayWrite.fromView a)
        (TypedArrayWrite.fromHeap a h) k value (.object id) =
      some (.normal true,TypedArrayWrite.fromHeap a h) :=
  TypedArrayWrite.indexed_iff.mpr ⟨n,tag,.invalid
    (fun eq => dest (Objects.Value.object.inj eq)) absent⟩

/-- Receiver-side rejections precede any definition or conversion. -/
theorem denied {d : Descriptor} {i : Nat} (valid : Valid a.record n i)
    (seen : r.own s = some d) (stop : action (some d) = .deny) (v : Objects.Value) :
    perform r s v (select a n r s) = some (false,s) := by
  rw [selected_iff.mpr (.data valid seen),stop];rfl
end JsProof.Test262.TypedOtherSet
