import Test262TypedColumnSuffix
import Test262TypedFilterCutRead
import Test262TypedFilterCutShrink

/-!
Separate materialization with ES2025 Set from the current draft's abrupt element conversion.
The pass theorem quantifies over byte order, permitted factory schedules and Float16 support.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFilterCut
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding same raises finish method family)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Callback (Plan Traversal)
open ArrayCallback (Method Invocation Trail Event)


open TypedAnswer (Seed)
open TypedColumn (normalize Writes)
open TypedSameType (Independent Stored)
open TypedSpeciesDefault (fresh fresh_length)
open DataViews (History)

open TypedWith (Image fetches)
open TypedSpecies (resultId)
open TypedTransform.Projection (Creates creates)


/-- If construction is instrumented to retain the fresh destination, both endian
orders expose the same prefix and untouched zero suffix on the abrupt path. -/
theorem Abrupt.destination {k : Element} {le : Bool} (fault : Abrupt k le) :
    ∃ log, Writes (fresh k 3) le 0 [.big 1] [.big 1] [] log ∧
      DataViews.Admits DataViews.Update.word log ∧
      ∀ pick, DataViews.Admits pick log →
        let a := TypedSameType.output k 3 le pick log
        a.value 0 = .primitive (.big 1) ∧ a.value 1 = .primitive (.big 0) ∧
          a.value 2 = .primitive (.big 0) := by
  obtain ⟨log,written,possible⟩ := fault.first
  have isBig : TypedArrayWrite.isBig k = true := by
    have fail := fault.failure
    cases h : TypedArrayWrite.isBig k with
    | true => rfl
    | false => rw [h] at fail;cases fail
  have z : TypedArrayResize.zeroValue k = .primitive (.big 0) := by
    cases k <;> cases isBig <;> rfl
  refine ⟨log,written,possible,fun pick allowed => ⟨written.read allowed (j:=0) rfl,?_,?_⟩⟩
  · apply (written.unwritten pick (j:=1) (by decide)).trans
    exact (TypedColumn.blank _ _ _ _).trans z
  · apply (written.unwritten pick (j:=2) (by decide)).trans
    exact (TypedColumn.blank _ _ _ _).trans z

def Case.seedSyntax (c : Case) : Column := match c with
  | .number | .first => []
  | _ => c.input

def Program.legal (p : Program) (k : Element) :=
  p.c.ready k && decide (p.result.output k = p.c.expected k ∧
    (p.c = .shrink → normalize k p.c.input = some p.c.input))

def Binds (area : Area) (p : Program) :=
  p.c.area = area ∧ p.n = p.c.count ∧ p.seed = p.c.seedSyntax ∧
  p.initial = p.c.head ∧ p.expectedCount = p.c.count

instance (a : Area) (p : Program) : Decidable (Binds a p) := by
  unfold Binds
  infer_instance

def verify (area : Area) (p : Program) :=
  decide (Binds area p) && (p.c.family.elements true).all p.legal

structure Passed (area : Area) (p : Program) : Prop where
  matched : Binds area p
  classification : p.c = .number → ∀ half k, k ∈ p.c.family.elements half →
    (floating k = true ↔ k ∈ TypedArrayFamily.floats half)
  detachment : p.c ≠ .shrink → ∀ flags : Features, ∀ half le,
    Every (fun f => Visits (fun k => p.result.output k = p.c.expected k ∧ Detached p.c k f le)
      (p.c.family.elements half)) (TypedArraySetup.factories .mutable flags)
  shrinking : p.c = .shrink → Shrink.Iterated ∧ (∀ flags : Features, flags.direct = [.passthrough]) ∧
    ∀ half le, Visits (fun k => p.result.output k = p.c.expected k ∧
      Shrink.Prepared k false le ∧ Shrink.Prepared k true le) (p.c.family.elements half)

theorem verified {area : Area} {p : Program} (ok : verify area p = true) : Passed area p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  have valid : ∀ {half : Bool} {k : Element}, k ∈ p.c.family.elements half →
      p.c.ready k = true ∧ p.result.output k = p.c.expected k ∧
        (p.c = .shrink → normalize k p.c.input = some p.c.input) := by
    intro half k hit
    have full : k ∈ p.c.family.elements true :=
      (p.c.family.admitted k true).mpr ⟨((p.c.family.admitted k half).mp hit).1,.inl rfl⟩
    have row := (checked_all _ _).mp ok.2 k full
    rw [Program.legal,Bool.and_eq_true,decide_eq_true_eq] at row
    exact row
  refine ⟨ok.1,?_,?_,?_⟩
  · intro h half k hit
    rw [h] at hit
    exact classifier (half:=half) hit
  · intro _ flags half le
    apply every
    intro f member
    apply TypedArrayFamily.visits_iff.mpr
    intro k hit
    exact ⟨(valid hit).2.1,detached (valid hit).1 member le⟩
  · intro eq
    refine ⟨Shrink.iterated,Features.only_passthrough,fun _ le =>
      TypedArrayFamily.visits_iff.mpr fun k hit => ?_⟩
    obtain ⟨ready,done,imp⟩ := valid hit
    have normalized := imp eq
    have result := (Bool.and_eq_true_iff.mp ready).2
    rw [eq] at normalized result
    exact ⟨done,Shrink.prepared false le normalized result,Shrink.prepared true le normalized result⟩

def Pass (area : Area) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse area ts = some p ∧ Passed area p

theorem passBoth {area : Area} {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse area ts = some p)
    (checked : verify area p = true) (mode : Bool) : Pass area mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedFilterCut
