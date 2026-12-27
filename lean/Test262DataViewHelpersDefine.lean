import Test262DataViewHelpersMake
import ObjectDefineOwn

/-! An initially extensible view receives two ordinary own properties.
The second is a non-enumerable configurable string-valued data property.
The expected descriptor is parsed independently. The terminal helper
performs the write/restore and delete probes in the ordinary heap. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewHelpers
open Objects

structure Data where
  text : Values.Text
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Repr, Lean.ToExpr

def Data.value (d : Data) := Objects.Value.primitive (.text d.text)

def Data.descriptor (d : Data) :=
  Descriptor.data d.value d.writable d.enumerable d.configurable

def Data.fields (d : Data) := Objects.Properties.Fields.full d.descriptor

structure Shape where
  setup : Setup
  first : Values.Text
  own : Values.Text
  second : Values.Text
  value : Data
  observed : Values.Text
  expected : Data
  deriving Repr, Lean.ToExpr

def Shape.firstKey (p : Shape) := Key.string p.first
def Shape.secondKey (p : Shape) := Key.string p.second

def extend (p : Shape) : Option (Object × Object) := do
  let obj := DataViewDirect.viewObject
  guard obj.extensible
  let first ← Objects.Properties.define obj p.firstKey {}
  guard (first.own (.string p.own)).isSome
  let second ← Objects.Properties.define first p.secondKey p.value.fields
  return (first,second)

def descriptorOK (p : Shape) (last : Object) :=
  decide (last.own (.string p.observed) =
    some (.data p.expected.value p.expected.writable false true)) &&
  decide (p.expected.enumerable = false ∧ p.expected.configurable = true)

def property (p : Shape) :=
  (make p.setup).isSome &&
    match extend p with
    | none => false
    | some (_,last) => descriptorOK p last

def unlikely := Objects.Value.primitive (.text (Assignments.ascii "unlikelyValue"))
def backup := Objects.Value.primitive (.text (Assignments.ascii "unlikelyValue2"))
def trial (old : Objects.Value) := if old = unlikely then backup else unlikely

theorem trial_fresh (old : Objects.Value) : old ≠ trial old := by
  rw [trial]
  split
  · rename_i eq;rw [eq];decide
  · assumption

structure Extended (p : Shape) (first second : Object) : Prop where
  extensible : DataViewDirect.viewObject.extensible = true
  defined : Objects.Properties.Applied DataViewDirect.viewObject p.firstKey {} first
  own : (first.own (.string p.own)).isSome = true
  additional : Objects.Properties.Applied first p.secondKey p.value.fields second

theorem extend_iff : extend p = some (a,b) ↔ Extended p a b := by
  constructor
  · intro done
    rw [extend] at done
    change (do
      let first ← Objects.Properties.define DataViewDirect.viewObject p.firstKey {}
      guard (first.own (.string p.own)).isSome
      let second ← Objects.Properties.define first p.secondKey p.value.fields
      pure (first,second)) = _ at done
    obtain ⟨first,created,more⟩ := Assign.bind_some_iff.mp done
    dsimp only [guard] at more
    cases own : (first.own (.string p.own)).isSome with
    | false => rw [own] at more;cases more
    | true =>
      rw [own] at more
      change (do
        let second ← Objects.Properties.define first p.secondKey p.value.fields
        pure (first,second)) = _ at more
      obtain ⟨second,added,last⟩ := Assign.bind_some_iff.mp more
      cases last
      exact ⟨rfl,Objects.Properties.define_iff.mp created,own,
        Objects.Properties.define_iff.mp added⟩
  · intro ok
    rw [extend]
    dsimp only
    rw [ok.extensible]
    dsimp only [Bind.bind,guard,Option.bind,ite_eq_left]
    rw [Objects.Properties.define_iff.mpr ok.defined]
    dsimp only
    rw [ok.own]
    rw [Objects.Properties.define_iff.mpr ok.additional];rfl

structure Verified (p : Shape) (r : Result) (a b : Object) : Prop where
  built : Created p.setup r
  additions : Extended p a b
  descriptor : b.own (.string p.observed) = some p.expected.descriptor
  hidden : p.expected.enumerable = false
  configurable : p.expected.configurable = true
  probes : ∀ (h : Heap Unit) (call : Calls Unit), ∃ after,
    let pair := h.allocate b
    Properties.Probed call pair.2 pair.1 (.string p.observed)
      p.expected.value (trial p.expected.value) p.expected.writable after

theorem property_iff :
    property p = true ↔ ∃ r a b, Verified p r a b := by
  rw [property,Bool.and_eq_true]
  constructor
  · rintro ⟨created,ok⟩
    cases made : make p.setup with
    | none => rw [made] at created;cases created
    | some r =>
      cases done : extend p with
      | none => rw [done] at ok;cases ok
      | some pair =>
        obtain ⟨a,b⟩ := pair
        rw [done] at ok
        dsimp only at ok
        rw [descriptorOK,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
        obtain ⟨found,hidden,config⟩ := ok
        refine ⟨r,a,b,created_iff.mp made,extend_iff.mp done,?_,hidden,config,?_⟩
        · rw [Data.descriptor,hidden,config];exact found
        · intro h call
          exact Properties.probed call (h.node_allocate b) found (trial_fresh _)
  · rintro ⟨r,a,b,ok⟩
    rw [created_iff.mpr ok.built,extend_iff.mpr ok.additions]
    refine ⟨rfl,?_⟩
    dsimp only
    have own := ok.descriptor
    rw [Data.descriptor,ok.hidden,ok.configurable] at own
    rw [descriptorOK,decide_eq_true own,decide_eq_true (And.intro ok.hidden ok.configurable)];rfl

end JsProof.Test262.DataViewHelpers
