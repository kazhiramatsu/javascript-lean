import FlowTypedSetOffsetSeries
import FlowTypedTransferDirect

/-! The staged parser functions, source spelling and input certificate
are shared with the existing offset profile. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetOffsetComposition
open TypedSetOffset
open TypedArrayFamily (Family Factory Features Visits)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Transfer (remote End)
open Objects.DataViews (Bytes)
open TypedSetCopy (slots load)
open TypedSetStore (Representative State)
open TypedSetStoreComposition (Built built_iff)
open TypedCtorNewComposition (expect expect_iff)
open TypedIntrinsic (dispatch dispatches)
open Flow.Linear (Code effect sequence isolate)
open Flow.TypedTransfer (Execution execution_iff Models)
open GeneratorMeta (V)
open ByteConversions (Column)
open DataViewFlow (Trace)
variable {a b : Witness} {h t : Bytes} {le half : Bool} {x : Arg} {i : Nat}
  {f : Factory} {e : Element} {k : Family} {xs ys : Column} {s : Supply} {r : Row}
  {p : TypedSetOffset.Program}
open TypedArraySetup (factories)
open IteratorFragments (Spells)
variable {fs : List Factory}

def Schedule (p : TypedSetOffset.Program) (half : Bool) (fs : List Factory) :=
  TypedTransferPlans.Direct (fun f e => Flow.Series.compile (allocate f e) p.rows)
    (Full p) (p.kind.elements half) fs

theorem schedule_iff : Schedule p half fs ↔
    ∀ f ∈ fs, Visits (Instance p f) (p.kind.elements half) :=
  TypedTransferPlans.direct_iff (fun _ _ => instance_iff)

def Checked (p : TypedSetOffset.Program) :=
  Trace (expect (p.rows.isEmpty = false)) () () () ∧
  ∀ flags half, Schedule p half (factories .mutable flags)

theorem checked_iff : Checked p ↔ Passed p := by
  rw [Checked,expect_iff]
  constructor
  · rintro ⟨ok,run⟩
    refine ⟨fun no => ?_,fun flags half => schedule_iff.mp (run flags half)⟩
    rw [no] at ok; cases ok
  · intro ok
    refine ⟨?_,fun flags half => schedule_iff.mpr (ok.constructors flags half)⟩
    cases hit : p.rows with
    | nil => exact False.elim (ok.nonempty hit)
    | cons => rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ Spells read true items source ∧
    grouped items = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSetOffset.Staged.Pass strict effective :=
  ⟨fun ⟨a,b,x,p,bind,header,spell,parse,ok⟩ =>
    ⟨a,b,x,p,bind,header,spell,parse,checked_iff.mp ok⟩,
    fun ⟨a,b,x,p,bind,header,spell,parse,ok⟩ =>
    ⟨a,b,x,p,bind,header,spell,parse,checked_iff.mpr ok⟩⟩

theorem passBoth {src pre source : String} (cert : TypedSetOffset.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedSetOffset.Staged.passBoth cert bind comment strict)

end JsProof.Test262.TypedSetOffsetComposition
