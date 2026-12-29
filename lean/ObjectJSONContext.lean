import ObjectDefineOwn

/-! ECMA-262 (2026) §§25.5.2.2–25.5.2.4. A parse record keeps the
original value, the exact source matched by that value, and child
references indexed by the property name. Array indices use their
decimal strings. This module accepts an abstract record table and
never infers source text by printing the converted value. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Reviver
open JsProof.Values (Text)

structure Record where
  value : Value
  source : Text
  child : Text → Option Nat

abbrev Records := Nat → Option Record

inductive Edition where
  | es2025
  | es2026 (table : Records) (origin : Option Record)

structure Context where
  source : Option Text
  deriving Repr, DecidableEq

def sourceKey := Key.string [115,111,117,114,99,101]

def fresh (proto : ObjectId) : Object := {prototype := some proto}

def create (proto : ObjectId) (k : Key) (v : Value) :=
  (fresh proto).put k (.fresh v)

theorem created (proto : ObjectId) (k : Key) (v : Value) :
    Properties.Applied (fresh proto) k (.full (.fresh v)) (create proto k v) :=
  Properties.define_iff.mp rfl

def Context.image (ctx : Context) (proto : ObjectId) :=
  match ctx.source with
  | none => fresh proto
  | some text => create proto sourceKey (.primitive (.text text))

theorem source_slot (ctx : Context) (proto : ObjectId) :
    (ctx.image proto).own sourceKey =
      ctx.source.map fun s => Descriptor.fresh (.primitive (.text s)) := by
  rw [Context.image]
  cases ctx.source with
  | none => rfl
  | some s => exact Object.own_put _ _ _

theorem fresh_context {S : Type} (h : Heap S) (proto : ObjectId) (ctx : Context) :
    let (id,t) := h.allocate (ctx.image proto)
    h.node id = none ∧ t.node id = some (ctx.image proto) ∧
      ∀ i o, h.node i = some o → t.node i = some o :=
  ⟨Heap.allocate_fresh h (ctx.image proto),Heap.node_allocate h (ctx.image proto),
   fun _ _ read => Heap.allocate_preserves read (ctx.image proto)⟩

def retained (v : Value) : Option Record → Option Record
  | none => none
  | some old => if old.value = v then some old else none

def primitiveSource (v : Value) (origin : Option Record) : Option Text :=
  match v with
  | .object _ => none
  | .primitive _ | .symbol _ => (retained v origin).map Record.source

def Edition.context (v : Value) : Edition → Option Context
  | .es2025 => none
  | .es2026 _ origin => some ⟨primitiveSource v origin⟩

def Edition.descend (v : Value) (k : Text) : Edition → Edition
  | .es2025 => .es2025
  | .es2026 table origin =>
    .es2026 table ((retained v origin).bind fun parent => (parent.child k).bind table)

theorem original_primitive (table : Records) (record : Record) (d : Values.Datum)
    (same : record.value = .primitive d) :
    (Edition.es2026 table (some record)).context (.primitive d) = some ⟨some record.source⟩ := by
  rw [Edition.context,primitiveSource,retained,ite_eq_left same]
  rfl

theorem unchanged_child (table : Records) (record : Record) (i : ObjectId) (k : Text)
    (same : record.value = .object i) :
    (Edition.es2026 table (some record)).descend (.object i) k =
      .es2026 table ((record.child k).bind table) := by
  rw [Edition.descend,retained,ite_eq_left same]
  rfl

theorem changed (table : Records) (record : Record) (v : Value) (k : Text)
    (other : record.value ≠ v) :
    (Edition.es2026 table (some record)).context v = some ⟨none⟩ ∧
    (Edition.es2026 table (some record)).descend v k = .es2026 table none := by
  constructor
  · cases v with
    | object => rfl
    | primitive | symbol => rw [Edition.context,primitiveSource,retained,ite_eq_right other]; rfl
  · rw [Edition.descend,retained,ite_eq_right other]; rfl

end JsProof.Objects.Reviver
