import JModelPrimitiveParentLinks
import JModelSeries
import FlowClassLineage

/-! Object.getPrototypeOf of an object does not allocate or call
conversion hooks. Its observed identity is forced under every boxing
realm. The alternative compares a constructor on the same path. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.PrimitiveParent
open Objects (Heap ObjectId Object Key Calls)
open Test262 Test262.PrimitiveSurface
open Test262.PrimitiveHome (key)
open Test262.IntrinsicPlans (Trace Code trace_iff bind_iff equal equal_iff ensure ensure_iff)
variable {p : PrimitiveSurface.Path} {h t : Heap Unit} {s : Site} {i : ObjectId} {k : Key}
  {v : Objects.Value}

def ParentRead (h : Heap Unit) (i : ObjectId) (v : Objects.Value) :=
  ∀ r, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.PrototypeGraph.objectGet r (.object i)) h)
    (Flow.VM.start (.done (.normal v)) h)

theorem parentRead : ParentRead h i v ↔
    ∃ o, h.node i = some o ∧ Objects.Prototypes.encode o.prototype = v := by
  constructor
  · intro ready
    let r : Objects.Boxing.Realm Unit := ⟨3,fun _ => none,fun x _ _ => x⟩
    have step := Flow.Linear.trace_iff.mp (ready r)
    rw [Flow.PrototypeGraph.object_effect,Objects.Lineage.object_agrees] at step
    obtain ⟨o,node,eq⟩ := Objects.Lineage.direct_iff.mp step
    exact ⟨o,node,Objects.Completion.normal.inj (congrArg Prod.fst eq).symm⟩
  · rintro ⟨o,node,rfl⟩ r
    rw [Flow.Linear.trace_iff,Flow.PrototypeGraph.object_effect,Objects.Lineage.object_agrees]
    exact Objects.Lineage.direct_iff.mpr ⟨o,node,rfl⟩

def Checked : PrimitiveProto.Program → Prop
  | .query q =>
    Located q.path ∧ Trace (resolve q.rhs) q.path.heap () q.path.heap ∧
    ParentRead q.path.heap q.path.id q.rhs.expected
  | .property site claim =>
    Located site.path ∧ Trace (equal site.path.id site.field.key site.value) site.path.heap () site.path.heap ∧
    Trace (expected site claim) site.path.heap () site.path.heap ∧
    ∃ w e c, site.path.node.own site.field.key = some (.data site.value w e c)

theorem checked (item : PrimitiveProto.Program) : PrimitiveProto.Verified item ↔ Checked item := by
  cases item with
  | query =>
    constructor
    · intro step
      exact ⟨located.mp step.source,resolves.mp step.answer,parentRead.mpr step.obtained⟩
    · rintro ⟨source,answer,read⟩
      exact ⟨located.mpr source,resolves.mpr answer,parentRead.mp read⟩
  | property site claim =>
    constructor
    · rintro ⟨source,read,want⟩
      obtain ⟨o,w,e,c,node,own⟩ := slot (exists_value site) read
      cases Option.some.inj (source.node.symm.trans node)
      exact ⟨located.mp source,value.mpr read,asserted.mp want,w,e,c,own⟩
    · rintro ⟨source,read,want,_⟩
      exact ⟨located.mpr source,value.mp read,asserted.mpr want⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {start : W}
    {src : String} {strict : Bool} :
    PrimitiveProto.Pass strict src ↔
      ∃ a b, Accepted sys start (DataViewNumericScan.lexCut a b) PrimitiveProto.parse strict src Checked :=
  exists_congr fun _ => exists_congr fun _ => Series.file checked

end JsProof.JSCert.Registered.PrimitiveParent
