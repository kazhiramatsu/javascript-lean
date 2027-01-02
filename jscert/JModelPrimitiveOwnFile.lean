import JModelPrimitiveOwnGate
import Test262PrimitiveDescriptor

/-! Both cuts of the lexer, all same-value assertions and the
mutating property probe are tied to a single parsed site. Even on
an array the field must use the ordinary non-index operation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.PrimitiveOwn
open Objects (Heap ObjectId Object Key Calls)
open Test262 Test262.PrimitiveSurface
open Test262.PrimitiveHome (key)
open Test262.IntrinsicPlans (Trace Code trace_iff bind_iff equal equal_iff ensure ensure_iff)
variable {p : PrimitiveSurface.Path} {h t : Heap Unit} {s : Site} {i : ObjectId} {k : Key}
  {v : Objects.Value}
open Test262.PrimitiveDescriptor (Expected Program)
open PrimitiveParent (expected Located located value shared slot exists_value)
open AccessorEdge (Probing probing)
variable {item : PrimitiveDescriptor.Program}

structure Checked (item : PrimitiveDescriptor.Program) : Prop where
  source : Located item.site.path
  heap : Inspected item item.site.path.heap
  nonIndex : item.site.field.key ≠ Objects.Assign.lengthKey ∧
    item.site.field.key.arrayIndex = none ∧
    ∀ o n w d, Objects.Arrays.defineSlot o n w item.site.field.key d =
      some (o.put item.site.field.key d)
  alias : item.aliasOfSet = true → FromSet item
  second : item.second.isSome = true → ThroughParent item
  guarded : item.guarded = true → Taken item.site

theorem checked (p : PrimitiveDescriptor.Program) :
    PrimitiveDescriptor.Verified p ↔ Checked p := by
  constructor
  · intro proof
    have ok := inspected proof
    exact ⟨located.mp proof.source,ok,ordinary p.site.field,
      fun yes => (alias_set ok).mp (proof.fromAlias yes),
      fun yes => (through ok).mp (proof.inheritedRead yes),taken proof⟩
  · intro ok
    have old := ok.heap
    refine ⟨located.mpr ok.source,⟨value.mp old.symbol,value.mp old.tag⟩,old.own,
      value.mp old.current,fun yes => (alias_set old).mpr (ok.alias yes),
      initial.mpr old.assertions,fun yes => (through old).mpr (ok.second yes),
      ?_,probing.mpr old.probe⟩
    intro yes
    have branch := ok.guarded yes
    exact ⟨branch.site,branch.method,received.mp branch.inherited,
      (present old.holder).mp branch.yes⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {start : W}
    {src : String} {strict : Bool} :
    PrimitiveDescriptor.Pass strict src ↔
      ∃ a b, Accepted sys start (DataViewNumericScan.lexCut a b) PrimitiveDescriptor.parse
        strict src Checked :=
  exists_congr fun _ => exists_congr fun _ => Series.file checked

end JsProof.JSCert.Registered.PrimitiveOwn
