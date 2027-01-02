import FlowTypedWithResizeAnswer
import FlowTypedArrayVisits
import FlowLinearFetch
import FlowTypedCtorNewData

/-! The extend case names a single constructor. Helper cases enumerate
all selected kinds in order, retaining both endiannesses and every
admissible initial byte representation for each kind. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWithResizeComposition
open TypedWithResize
open TypedArrayFamily (Factory Features)
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes Admits Update replay)
open TypedArrayStates (targetId bufferId target)
open TypedTracking (Shape snap layout witness)
open TypedSetGate (isBig)
open GeneratorMeta (V)
open Flow.Linear (Code effect require)
open Flow.TypedRanges (Decision)
open DataViewFlow (Trace)
variable {a : TypedWithResize.Profile} {p : TypedWithResize.Program} {q : Decision}
  {e : Element} {le : Bool} {mem : Bytes} {log : Objects.DataViews.History}
open TypedArrayVisits (visit visit_iff)
open TypedArrayFamily (Visits visits_iff)
open TypedCtorNewComposition (expect expect_iff)
open TypedArrayFactoryComposition (required)
open Flow.Linear (fetch fetch_runs)
variable {half : Bool}

def step (p : TypedWithResize.Program) (e : Element) : Code Unit Unit :=
  fetch (TypedArrayFamily.own e .constructor (.named "BYTES_PER_ELEMENT")) fun d =>
    require (d = .data (TypedArrayBrands.number e.bytes) false false false) <|
    require (e.bytes ≤ 8) <| expect (TypedArrayWrite.isBig e = isBig p.family)

theorem step_iff :
    Trace (step p e) () () () ↔
      (TypedArrayFamily.own e .constructor (.named "BYTES_PER_ELEMENT") =
        some (.data (TypedArrayBrands.number e.bytes) false false false) ∧ e.bytes ≤ 8) ∧
      TypedArrayWrite.isBig e = isBig p.family := by
  rw [step,Trace,Flow.VM.execution_iff,fetch_runs]
  constructor
  · rintro ⟨d,found,next⟩
    obtain ⟨rfl,small,kind⟩ := Flow.Linear.require_iff.mp next |>.imp_right Flow.Linear.require_iff.mp
    exact ⟨⟨found,small⟩,expect_iff.mp (Flow.VM.execution_iff.mpr kind)⟩
  · rintro ⟨⟨found,small⟩,kind⟩
    exact ⟨_,found,Flow.Linear.require_iff.mpr ⟨rfl,Flow.Linear.require_iff.mpr
      ⟨small,Flow.VM.execution_iff.mp (expect_iff.mpr kind)⟩⟩⟩

def Obligations (a : TypedWithResize.Profile) (p : TypedWithResize.Program) (q : Decision)
    (e : Element) :=
  observed p e ∧ ∀ le, ∃ log, Originated p.shape e le log ∧
    ∀ pick, Admits pick log → Run a p q e le (replay pick log)

theorem called_iff :
    (Trace (step p e) () () () ∧ Obligations a p q e) ↔ Called a p q e := by
  rw [step_iff]
  constructor
  · rintro ⟨⟨width,kind⟩,assertions,all⟩
    refine ⟨width,kind,assertions,?_⟩
    intro le
    obtain ⟨log,written,ran⟩ := all le
    exact ⟨log,originated_iff.mp written,fun pick adm => run_iff.mp (ran pick adm)⟩
  · intro old
    refine ⟨⟨old.size,old.kind⟩,old.assertions,?_⟩
    intro le
    obtain ⟨log,written,ran⟩ := old.all le
    exact ⟨log,originated_iff.mpr written,fun pick adm => run_iff.mpr (ran pick adm)⟩

def Roster (a : TypedWithResize.Profile) (p : TypedWithResize.Program) (q : Decision) (half : Bool) :=
  let xs := kinds a p.family half
  Trace (visit (step p) xs) () xs () ∧ ∀ e ∈ xs, Obligations a p q e

theorem roster_iff : Roster a p q half ↔ Visits (Called a p q) (kinds a p.family half) := by
  rw [visits_iff]
  constructor
  · rintro ⟨ran,all⟩ e hit
    exact called_iff.mp ⟨(visit_iff.mp ran).2 e hit,all e hit⟩
  · intro all
    exact ⟨visit_iff.mpr ⟨rfl,fun e hit => (called_iff.mpr (all e hit)).1⟩,
      fun e hit => (called_iff.mpr (all e hit)).2⟩

def Checked (a : TypedWithResize.Profile) (p : TypedWithResize.Program) :=
  (a ≠ .extend → ∀ flags : Features, flags.direct = [.passthrough]) ∧
  (a = .extend → ∀ half, kinds a p.family half = [.int8]) ∧
  (p.family = .numeric → ∀ half e, e ∈ p.family.elements half →
    (floating e = true ↔ e ∈ TypedArrayFamily.floats half)) ∧
  ∃ q, Selection a p q ∧ ∀ half, Roster a p q half

theorem checked_iff : Checked a p ↔ Passed a p := by
  constructor
  · rintro ⟨direct,fixed,kind,q,selected,all⟩
    exact ⟨direct,fixed,kind,q,selection_iff.mp selected,fun half => roster_iff.mp (all half)⟩
  · rintro ⟨direct,fixed,kind,q,selected,all⟩
    exact ⟨direct,fixed,kind,q,selection_iff.mpr selected,fun half => roster_iff.mpr (all half)⟩

def Pass (a : TypedWithResize.Profile) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse a ts = some p ∧ Checked a p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass a strict effective ↔ TypedWithResize.Pass a strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse a ts = some p)
    (checked : verify a p = true) (mode : Bool) : Pass a mode (script mode src) :=
  pass_iff.mpr (TypedWithResize.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedWithResizeComposition
