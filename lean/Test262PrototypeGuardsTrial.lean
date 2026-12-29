import Test262PrototypeGuardsFacts

/-! The pinned property helper uses one as its write trial for the
length zero and "unlikelyValue" for an empty String name. A successful
configurability probe removes the entry on this fresh Script realm. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 10000
namespace JsProof.Test262.PrototypeGuards
open Objects
open PrototypeGlobals (initial State World key invoke parent)
open DescriptorScripts (V)

inductive Metadata where
  | length | name
  deriving Repr, Lean.ToExpr

def Metadata.key : Metadata → Key
  | .length => PrototypeGlobals.key "length"
  | .name => PrototypeGlobals.key "name"

def Metadata.value : Metadata → V
  | .length => .primitive (.number .posZero)
  | .name => .primitive (.text [])

def Metadata.trial : Metadata → V
  | .length => .primitive (.number (.ofNat 1))
  | .name => .primitive (.text (Assignments.ascii "unlikelyValue"))

structure Fields where
  value : Values.Datum
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Repr, Lean.ToExpr

def Fields.agrees (fields : Fields) (m : Metadata) :=
  Properties.same (.primitive fields.value) m.value &&
    !fields.writable && !fields.enumerable && fields.configurable

def Fields.Matches (fields : Fields) (m : Metadata) :=
  Objects.Value.primitive fields.value = m.value ∧ fields.writable = false ∧
    fields.enumerable = false ∧ fields.configurable = true

theorem agrees_iff {fields : Fields} {m : Metadata} :
    fields.agrees m = true ↔ fields.Matches m := by
  unfold Fields.agrees Fields.Matches
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Properties.same_iff,
    Bool.not_eq_true',Bool.not_eq_true']
  exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨a,b,c,d⟩,fun ⟨a,b,c,d⟩ => ⟨⟨⟨a,b⟩,c⟩,d⟩⟩

theorem present (m : Metadata) :
    PrototypeGlobals.functionPrototype.own m.key = some (.data m.value false false true) := by
  cases m <;> rfl

theorem probe (m : Metadata) :
    ∃ after, Properties.Probed invoke initial parent m.key m.value m.trial false after := by
  apply Properties.probed invoke PrototypeGlobals.function_proto.1 (present m)
  cases m <;> decide +kernel

end JsProof.Test262.PrototypeGuards
