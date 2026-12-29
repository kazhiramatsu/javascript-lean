import Test262MathSqrtLiteral
import ObjectArrayJoinDense
import ObjectRules

/-!
Construct one fresh two-element array per row and then the outer array of object identities. Every observed length or index resolves to an own data property. The absent prototype in the local projection is unobservable because every relevant read is an own hit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathSqrt
open JsProof.Values
open Binary64 (units infinity)
open Decimal (scale significandAt significand_parity)
open JsProof.Objects
open ArrayJoin (item)
open Assign (indexKey lengthKey)

abbrev Program := List Row
abbrev Memory := Heap Unit
def box (v : Number) : Objects.Value := .primitive (.number v)

def Row.object (r : Row) :=
  Arrays.build none 2 [r.argument.read.map box,r.expected.read.map box]

def fill (h : Memory) : Program → List ObjectId × Memory
  | [] => ([],h)
  | r::rs =>
    let (i,t) := h.allocate r.object
    let (ids,u) := fill t rs
    (i::ids,u)

theorem fill_length (h : Memory) (rs : Program) : (fill h rs).1.length = rs.length := by
  induction rs generalizing h with
  | nil => rfl
  | cons _ _ ih =>
    rw [fill,List.length_cons]
    exact congrArg Nat.succ (ih _)

theorem fill_keeps {h : Memory} (hit : h.node i = some o) (rs : Program) :
    (fill h rs).2.node i = some o := by
  induction rs generalizing h with
  | nil => exact hit
  | cons r _ ih => exact ih (Heap.allocate_preserves hit r.object)

theorem fill_locates (h : Memory) {rs : Program} (atRow : item rs i = some r) :
    ∃ j, item (fill h rs).1 i = some j ∧ (fill h rs).2.node j = some r.object := by
  induction rs generalizing h i with
  | nil => cases atRow
  | cons s ss ih =>
    cases i with
    | zero =>
      cases atRow
      exact ⟨_,rfl,fill_keeps (h.node_allocate r.object) ss⟩
    | succ i => exact ih (h.allocate s.object).2 atRow

def table (h : Memory) (rs : Program) : ObjectId × Memory :=
  let (ids,t) := fill h rs
  t.allocate (ArrayJoin.Dense.array Objects.Value.object ids)

def DataAt (h : Memory) (i : Nat) (k : Key) (x : Objects.Value) :=
  ∀ call : Calls Unit, Get call h i k (.object i) 1 (.normal x,h)

theorem data_at {h : Memory} {o : Object} (slot : h.node i = some o)
    (field : o.own k = some (.data x w e c)) : DataAt h i k x :=
  fun _ => ⟨_,.own slot field,.data⟩

theorem table_length (h : Memory) (rs : Program) :
    DataAt (table h rs).2 (table h rs).1 lengthKey (box (.ofNat rs.length)) := by
  let made := fill h rs
  let outer := ArrayJoin.Dense.array Objects.Value.object made.1
  have size : outer.own lengthKey = some (Arrays.lengthDesc rs.length true) := by
    rw [← fill_length h rs]
    rfl
  exact data_at (made.2.node_allocate outer) size

theorem table_index (h : Memory) {rs : Program} (small : rs.length ≤ Arrays.maxLength)
    (seen : item rs i = some r) : ∃ j,
    DataAt (table h rs).2 (table h rs).1 (indexKey i) (.object j) ∧
    (table h rs).2.node j = some r.object := by
  let made := fill h rs
  let outer := ArrayJoin.Dense.array Objects.Value.object made.1
  obtain ⟨j,slot,pair⟩ := fill_locates h seen
  have size : made.1.length ≤ Arrays.maxLength := by rw [← fill_length h rs] at small;exact small
  exact ⟨j,data_at (made.2.node_allocate outer)
    (ArrayJoin.Dense.property Objects.Value.object size slot),Heap.allocate_preserves pair outer⟩

theorem pair_reads {h : Memory} {r : Row} (slot : h.node i = some r.object)
    (a : r.argument.read = some x) (b : r.expected.read = some y) :
    DataAt h i (indexKey 0) (box x) ∧ DataAt h i (indexKey 1) (box y) := by
  rw [Row.object,a,b] at slot
  exact ⟨data_at (w:=true) (e:=true) (c:=true) slot rfl,data_at (w:=true) (e:=true) (c:=true) slot rfl⟩

end JsProof.Test262.MathSqrt
