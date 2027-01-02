import FlowTypedSetTablesRun
import FlowTypedSetGateLookup
import Test262TypedSetTablesEntry

/-! Keep the byte function of the relational operation as a witness.
The actual allocation agrees at every address and is equal even as a
function for an empty fill. Shared initializations are single-agent. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetTablesComposition
open TypedSetTables
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Transfer (rawOps remote End)
open Objects.DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Family Factory Features)
open Flow.Linear (Code machine expansion effect sequence fetch require)
open DataViewFlow (Trace)
open GeneratorMeta (V)
open ByteConversions (Column atIndex)
variable {h t : Bytes} {a b : Witness} {i j n m : Nat} {v : V} {le : Bool}
  {xs ys : Column} {s : Source} {f : Factory} {e : Element} {p : TypedSetTables.Program}
open TypedSetCopyComposition (read contents_iff)
open TypedSetGateComposition (Linked linked_iff)
open TypedCtorNewComposition (expect expect_iff)
open TypedSetCopy (Pair)
open TypedArrayIndex (exactCell)
open Objects.TypedArrays.Species (big)
open TypedSetGate (secondary)
open TypedArrayStates (bufferId)
variable {q : Supply} {r : Entry} {src dst last : Bytes}

def Created (q : Supply) (xs : Column) (e : Element) (f : Factory) (le : Bool) (h : Bytes) :=
  Trace (expect (xs.length ≤ 10)) () () () ∧
  TypedFill.Initialized (q.example xs) e (q.select f) le h ∧
  Trace (expect ((view q xs e f).length = some xs.length)) () () () ∧
  Trace (read (view q xs e f) le h 0 xs) () () ()

theorem created_iff : Created q xs e f le h ↔ Initialized q xs e f le h := by
  rw [Created,expect_iff,TypedFill.initialized_iff,expect_iff,contents_iff]
  exact ⟨fun ⟨n,a,l,w⟩ => ⟨n,a,l,w⟩,fun ok => ⟨ok.small,ok.prepared,ok.size,ok.exact⟩⟩

def SourceReady (e : Element) (f : Factory) (le : Bool) (h : Bytes) : Source → Prop
  | .slice => True
  | .fixed kind ctor xs => Created kind xs (ctor.choose e) f le h

theorem source_iff : SourceReady e f le h s ↔ s.Prepared e f le h := by
  cases s with
  | slice => exact Iff.rfl
  | fixed => exact created_iff

def PairReady (s : Source) (r : Entry) (e : Element) (f : Factory) (le : Bool)
    (src dst : Bytes) :=
  Created r.chosen r.initial e f le dst ∧
  (∀ cap, Linked (TypedStaticStore.layout r.initial.length e (r.chosen.select f)) cap) ∧
  Pair (r.source s e f) (r.target e f) (s.cells r).length r.initial.length ∧
  Trace (expect (big (r.source s e f).view.element = big (r.target e f).view.element)) () () () ∧
  Trace (expect ((s.cells r).all (exactCell (r.target e f).view.element) = true)) () () () ∧
  Trace (read (r.source s e f) le (s.pair src dst) 0 (s.cells r)) () () () ∧
  Trace (read (r.target e f) le (s.pair src dst) 0 r.initial) () () ()

theorem pair_iff : PairReady s r e f le src dst ↔ Before s r e f le src dst := by
  rw [PairReady,created_iff,expect_iff,expect_iff,contents_iff,contents_iff]
  exact ⟨fun ⟨a,m,g,k,x,b,c⟩ => ⟨a,fun cap => linked_iff.mp (m cap),g,k,x,b,c⟩,
    fun ok => ⟨ok.original,fun cap => linked_iff.mpr (ok.lookup cap),ok.geometry,ok.kind,
      ok.exact,ok.sourceRead,ok.targetRead⟩⟩

def Row (s : Source) (r : Entry) (e : Element) (f : Factory) (le : Bool)
    (src dst last : Bytes) :=
  PairReady s r e f le src dst ∧
  Moved (r.source s e f) (r.target e f) le r.displacement r.offset
    r.initial (s.cells r) (s.pair src dst) last ∧
  Trace (expect ((r.target e f).length = some r.expected.length)) () () () ∧
  Trace (read (r.target e f) le last 0 r.expected) () () () ∧
  ∀ kind ctor xs, s = .fixed kind ctor xs →
    (∀ i, last secondary i = src bufferId i) ∧
    Trace (read (r.source s e f) le last 0 xs) () () ()

theorem row_iff : Row s r e f le src dst last ↔ Completed s r e f le src dst last := by
  rw [Row,pair_iff,moved_iff,expect_iff,contents_iff]
  constructor
  · rintro ⟨a,b,c,d,g⟩
    exact ⟨a,b,c,d,fun k m xs eq => (and_congr Iff.rfl contents_iff).mp (g k m xs eq)⟩
  · intro ok
    exact ⟨ok.initial,ok.run,ok.shape,ok.values,fun k m xs eq =>
      (and_congr Iff.rfl contents_iff).mpr (ok.retained k m xs eq)⟩

end JsProof.Test262.TypedSetTablesComposition
