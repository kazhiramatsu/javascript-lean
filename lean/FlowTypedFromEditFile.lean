import FlowTypedFromEditPrepare
import FlowTypedStorageRead
import FlowTypedStorageGetter
import FlowTypedRegionConversions
import FlowTypedCtorNewData

/-! Verify both byte orders. The trace includes the first-cell read
only when the script requests it. The length getter still runs for
detached and out-of-bounds views. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFromEditComposition
open TypedFromEdit
open TypedStaticEdit (Image)
open Objects.TypedArrays.Static (Phase End)
open Flow.Linear (Code machine expansion effect sequence fetch require isolate isolate_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V key)
open TypedStaticGate.Id (ctor src typed fromFn)
variable {h t : Memory} {p : TypedFromEdit.Program} {q : Config} {le : Bool}
open Objects (Calls Heap)
open Objects.TypedArrays.Species (number)
open Objects.Assign (indexKey)
open TypedCtorNewComposition (expect expect_iff)
open TypedArrayFactoryComposition (followed)
variable {a b : Image} {z : End State} {want : Option Nat}

def First (q : Config) (le : Bool) (a : Image) (want : Option Nat) :=
  ∀ v, want = some v → ∀ (S : Type) (h : Heap S) fn fuel,
    TypedStorage.Read fn (a.snap (q.layout le)) h (indexKey 0) (.object q.target)
      fuel (.normal (number v)) h

theorem first_iff : First q le a want ↔ Seen q le a want :=
  ⟨fun h v eq S g fn fuel => TypedStorage.read_iff.mp (h v eq S g fn fuel),
    fun h v eq S g fn fuel => TypedStorage.read_iff.mpr (h v eq S g fn fuel)⟩

def Case (p : TypedFromEdit.Program) (le : Bool) (a b : Image) (z : End State) :=
  Ready p le a b ∧ Called p.config le (initial p.config a b) z ∧
  Trace (expect (Completed p le z)) () () () ∧
  TypedStorage.Returned p.config.project z.heap.extra.dest.capacity .length (number p.length) ∧
  First p.config le z.heap.extra.dest p.first

theorem case_iff : Case p le a b z ↔ ResultFacts p le a b z := by
  rw [Case,ready_iff,called_iff,expect_iff,TypedStorage.returned_iff,first_iff]
  exact ⟨fun ⟨m,n,r,s,t⟩ => ⟨m,n,r,s,t⟩,fun x => ⟨x.setup,x.called,x.order,x.length,x.first⟩⟩

def offset : TypedRegionComposition.Steps Unit := ⟨.done (.ok 0),none⟩

theorem no_count {input : Objects.TypedArrays.Region.Input Unit}
    (zero : ∀ s, input.offset s = (.ok 0,s)) (no : input.count = none) :
    TypedRegionComposition.Implements offset input := by
  constructor
  · intro h; rw [zero]; rfl
  · rw [no]; exact True.intro

def Checked (p : TypedFromEdit.Program) :=
  Trace ((expect (p.start ≤ p.maximum.getD p.start)).bind fun _ => expect (inputs p = true))
    () () () ∧
  Trace (TypedRegionComposition.construct p.construct p.config.target offset) ()
    (.ok (p.zero.snap (p.config.layout false)).record) () ∧
  (∀ (a b : Image) (fn : Calls State),
    let h := initial p.config a b
    TypedIntrinsic.Read fn h typed (key "from") h.nodes.length (.normal (.object fromFn)) h ∧
    TypedIntrinsic.Read fn h fromFn (key "call") h.nodes.length (.normal (.object fromCall)) h) ∧
  ∀ le, ∃ a b z, Case p le a b z

theorem checked_iff : Checked p ↔ Passed p := by
  have good : TypedRegionComposition.Implements offset p.construct :=
    no_count (fun _ => rfl) rfl
  rw [Checked,followed,expect_iff,expect_iff,TypedRegionComposition.construct_iff good]
  constructor
  · rintro ⟨⟨size,ok⟩,built,reads,orders⟩
    refine ⟨size,ok,built,fun a b fn =>
      ⟨TypedIntrinsic.trace_iff.mp (reads a b fn).1,
       TypedIntrinsic.trace_iff.mp (reads a b fn).2⟩,?_⟩
    intro le
    obtain ⟨a,b,z,r⟩ := orders le
    exact ⟨a,b,z,case_iff.mp r⟩
  · intro h
    refine ⟨⟨h.allocation,h.preflight⟩,h.constructor,fun a b fn =>
      ⟨TypedIntrinsic.trace_iff.mpr (h.method a b fn).1,
       TypedIntrinsic.trace_iff.mpr (h.method a b fn).2⟩,?_⟩
    intro le
    obtain ⟨a,b,z,r⟩ := h.orders le
    exact ⟨a,b,z,case_iff.mpr r⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedFromEdit.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedFromEdit.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedFromEditComposition
