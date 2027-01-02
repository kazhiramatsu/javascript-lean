import FlowTypedDefineSteps
import FlowTypedCallbackInit
import FlowTypedStorageRead
import FlowTypedStorageGetter

/-! Compare the ordinary heap with actual typed-array descriptors
after the last probe. The index, byte order and chosen representation
are retained. An empty view still exposes the branded length getter. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedDefineComposition
open TypedDefine
open Objects (Heap ObjectId Object Key)
open GeneratorMeta (V flag key num)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Family Factory Features)
open Flow.Linear (Code effect store fetch require insist machine)
open DataViewFlow (Trace)
variable {p : TypedDefine.Program} {a : EnvironmentView} {h t : Frame}
  {family : Family} {s : Style} {q : Key} {e : Element} {f : Factory}
open TypedArrayIndex (Snapshot Classified)
open TypedArrayIndexComposition (descriptor descriptor_eq)
open Objects.Assign (indexKey)
open Objects.DataViews (Bytes)
open TypedArraySetup (tracks Request)
variable {mem : Bytes} {le : Bool} {m : Memory} {view : Snapshot}

def Matches (m : Memory) (a : Snapshot) :=
  ∃ o, m.node 1 = some o ∧ ∀ i, i ≤ 2 →
    Trace (descriptor a (.ofNat i)) () (o.own (indexKey i)) ()

theorem matches_iff : Matches m view ↔ Matched m view := by
  refine exists_congr fun o => and_congr Iff.rfl
    (forall_congr' fun i => forall_congr' fun _ => ?_)
  rw [Trace,Flow.Linear.Query.trace,descriptor_eq,Option.some.injEq,eq_comm]

def Unindexed (e : Element) (f : Factory) (a : Snapshot) :=
  TypedStorage.Returned ((Request.via 0).layout e f) (.live (0*e.bytes)) .length (num 0) ∧
  ∀ (S : Type) (call : Objects.Calls S) (h : Heap S) (fuel : Nat),
    TypedStorage.Read call a h (indexKey 0) (.object a.record.id) fuel (.normal .undef) h

theorem unindexed_iff : Unindexed e f view ↔ EmptyReads e f view :=
  and_congr TypedStorage.returned_iff (forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => TypedStorage.read_iff)

def Trial (family : Family) (s : Style) (q : Key) (e : Element) (f : Factory)
    (le : Bool) (mem : Bytes) (t : Frame) :=
  TypedFill.Initialized (source family s) e f le mem ∧
  (∀ n, Classified (Name.ref q n) .ordinary ∧ (Name.ref q n).arrayIndex = none) ∧
  (s.onlyFixed = true → tracks f = false) ∧
  Actions ⟨s,family,q⟩ (start family s) s.steps t ∧
  Matches t.heap (View family s e f le mem) ∧
  (s.loop = true → Unindexed e f (View family s e f le mem))

theorem trial_iff : Trial family s q e f le mem t ↔ Executed family s q e f le mem t := by
  rw [Trial,TypedFill.initialized_iff,actions_iff,matches_iff,unindexed_iff]
  exact ⟨fun ⟨a,b,c,d,g,h⟩ => ⟨a,b,c,d,g,h⟩,fun r =>
    ⟨r.made,r.ordinary,r.closed,r.actions,r.visible,r.noIndex⟩⟩

end JsProof.Test262.TypedDefineComposition
