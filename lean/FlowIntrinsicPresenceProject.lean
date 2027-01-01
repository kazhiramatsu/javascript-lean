import FlowIntrinsicPresenceOrder
import FlowObjectAccept
import Test262IntrinsicPresence

/-!
The universal observation quantifies over any ordinary heap with
a represented slot matching the intrinsic's shape. The concrete
projection first allocates the receiver, then resolves the inherited
method on the two-object path before invoking it on that receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntrinsicPresenceComposition
open Objects IntrinsicPresence IntrinsicPlans
open GeneratorMeta (V flag str key)
open IntrinsicOwn (Origin)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {h t : Heap S} {i : ObjectId}
  {p : IntrinsicPresence.Program} {d : Descriptor} {src : Origin}
  {sym : SymbolId} {vis : OwnCheck.Probe.Visible} {ops : Conversion.Operations S}

def assertion (p : IntrinsicPresence.Program) (ops : Conversion.Operations S)
    (sym : SymbolId) (vis : OwnCheck.Probe.Visible) (i : ObjectId) : Code S Unit :=
  Flow.ObjectEffect.normal (OwnProbeComposition.invoke ops sym vis p.api (.object i)
    (str p.site.property)) fun actual => ensure (decide (actual = flag p.expected))

theorem assertion_iff : Runs sys (assertion p ops sym vis i) h () t ↔
    OwnCheck.Probe.Checked ops sym vis p.api (.object i) (str p.site.property) h
      (.normal (flag p.expected),t) := by
  rw [assertion,Flow.ObjectEffect.normal_iff]
  constructor
  · rintro ⟨_,_,run,last⟩
    obtain ⟨eq,rfl⟩ := ensure_iff.mp last
    cases of_decide_eq_true eq
    exact OwnProbeComposition.invoke_iff.mp run
  · intro step
    exact ⟨_,_,OwnProbeComposition.invoke_iff.mpr step,ensure_iff.mpr ⟨decide_eq_true rfl,rfl⟩⟩

theorem called_iff : Trace (assertion p ops sym vis i) h () h ↔ Called p ops sym vis h i :=
  trace_iff.trans assertion_iff

def method (p : IntrinsicPresence.Program) (i : ObjectId) : Code OwnCheck.Context Unit :=
  .read fun h => ensure (decide (search h i (key p.api.name) 2 =
    some (some ⟨OwnCheck.objectProto,.data (.object p.api.id) true false true⟩)))

theorem method_iff {h t : OwnCheck.State} :
    Trace (method p receiver) h () t ↔ Inherited p h ∧ h = t := by
  rw [trace_iff,method,Runs.read_iff,ensure_iff,decide_eq_true_iff]
  exact and_congr_left' search_iff.symm

def exercise (p : IntrinsicPresence.Program) (i : ObjectId) : Code OwnCheck.Context Unit :=
  seq (method p i) (assertion p OwnCheck.ops OwnCheck.toPrimitive OwnCheck.visible i)

theorem exercise_iff {h : OwnCheck.State} :
    Trace (exercise p receiver) h () h ↔
      Inherited p h ∧ Called p OwnCheck.ops OwnCheck.toPrimitive OwnCheck.visible h receiver := by
  rw [exercise,trace_seq]
  constructor
  · rintro ⟨_,first,last⟩
    obtain ⟨seen,rfl⟩ := method_iff.mp first
    exact ⟨seen,called_iff.mp last⟩
  · rintro ⟨seen,ran⟩
    exact ⟨_,method_iff.mpr ⟨seen,rfl⟩,called_iff.mpr ran⟩

def create (p : IntrinsicPresence.Program) (d : Descriptor) : Code OwnCheck.Context ObjectId :=
  .read fun h =>
    let (i,t) := h.allocate (image p.site d)
    .write t (.done i)

theorem created {j : ObjectId} {t : OwnCheck.State} :
    Trace (create p d) OwnCheck.initial j t ↔ receiver = j ∧ state p.site d = t := by
  rw [trace_iff,create,Runs.read_iff,Runs.write_iff,Runs.done_iff]
  rfl

def program (p : IntrinsicPresence.Program) (d : Descriptor) : Code OwnCheck.Context Unit :=
  (create p d).bind (exercise p)

theorem projected_iff :
    Trace (program p d) OwnCheck.initial () (state p.site d) ↔ Projected p d := by
  rw [program,bind_iff]
  constructor
  · rintro ⟨_,_,start,last⟩
    obtain ⟨rfl,rfl⟩ := created.mp start
    exact exercise_iff.mp last
  · exact fun ok => ⟨_,_,created.mpr ⟨rfl,rfl⟩,exercise_iff.mpr ok⟩

theorem appended {A : Type} {a : A} {next : Code OwnCheck.Context A} {u : OwnCheck.State}
    (ok : Projected p d) :
    Trace (seq (program p d) next) OwnCheck.initial a u ↔
      Trace next (state p.site d) a u := by
  rw [trace_seq]
  constructor
  · rintro ⟨_,run,last⟩
    cases (unique (projected_iff.mpr ok) run).2
    exact last
  · exact fun tail => ⟨_,projected_iff.mpr ok,tail⟩

end JsProof.Test262.IntrinsicPresenceComposition
