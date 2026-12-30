import Test262IntrinsicOwnMaterialize
import ObjectDefineOwn
import Test262StringCoercion

/-! The repeated descriptor helper, once for all writable own data
properties of this shape. Each single-field redefinition is an
ordinary ValidateAndApplyPropertyDescriptor success. The two fresh
descriptor objects retain the same value, including object identity. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4300000

namespace JsProof.Test262.RegExpInstanceStorage
open Objects
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open Values (Datum Text Number)
open IntrinsicOwn (Part getOwnDescriptor Fresh Reads)

def data (v : Objects.Value) := Descriptor.data v true false false

def Four (h : World) (j : ObjectId) (v : Objects.Value) : Prop :=
  Reads h j Part.value.key v ∧
  Reads h j Part.writable.key (.primitive (.flag true)) ∧
  Reads h j Part.enumerable.key (.primitive (.flag false)) ∧
  Reads h j Part.configurable.key (.primitive (.flag false))

theorem displayed {h t : World} (fresh : Fresh h t protoId j (data v)) : Four t j v :=
  ⟨fresh.read rfl,fresh.read rfl,fresh.read rfl,fresh.read rfl⟩

def Rewritten (o : Object) (k : Key) (v : Objects.Value) :=
  Objects.Properties.Applied o k {value := some v} o ∧
  Objects.Properties.Applied o k {writable := some true} o ∧
  Objects.Properties.Applied o k {enumerable := some false} o ∧
  Objects.Properties.Applied o k {configurable := some false} o

theorem reapplied {o : Object} (hit : o.own k = some (data v)) : Rewritten o k v := by
  have identity : Objects.Properties.install o k (data v) = o := ite_eq_left hit
  have unchanged (f : Objects.Properties.Fields)
      (yes : Objects.Properties.validate o.extensible (some (data v)) f = some (data v)) :
      Objects.Properties.Applied o k f o := by
    refine ⟨data v,Objects.Properties.validate_iff.mp ?_,identity⟩
    rw [hit]
    exact yes
  exact ⟨unchanged _ rfl,unchanged _ rfl,unchanged _ rfl,unchanged _ rfl⟩

def Inspected (h : World) (i : ObjectId) (k : Key) (v : Objects.Value) :=
  ∃ o d t d₂ u, h.node i = some o ∧ o.own k = some (data v) ∧
    getOwnDescriptor h i 0 k = some (.normal (.object d),t) ∧
    Fresh h t 0 d (data v) ∧ Four t d v ∧ Rewritten o k v ∧
    getOwnDescriptor t i 0 k = some (.normal (.object d₂),u) ∧
    Fresh t u 0 d₂ (data v) ∧ Four u d₂ v ∧ d ≠ d₂ ∧
    u.node i = some o ∧ u.extra = h.extra

theorem inspect {h : World} (node : h.node i = some o)
    (hit : o.own k = some (data v)) : Inspected h i k v := by
  obtain ⟨d,t,first,f⟩ := IntrinsicOwn.returned node hit 0
  obtain ⟨e,u,second,g⟩ := IntrinsicOwn.returned (f.preserves node) hit 0
  refine ⟨o,d,t,e,u,node,hit,first,f,displayed f,reapplied hit,second,g,
    displayed g,?_,g.preserves (f.preserves node),g.extra.trans f.extra⟩
  intro eq
  have missing := g.allocated
  rw [← eq,f.result] at missing
  cases missing

end JsProof.Test262.RegExpInstanceStorage
