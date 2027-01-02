import FlowTypedNaNInputs
import FlowTypedNaNRows
import FlowTypedNaNSlice
import FlowTypedNaNWithin
import Test262TypedNaNCopy

/-! One helper iteration executes the selected initialization for
each byte order. The attached runs cover every legal encoding of that
history, with no choice fixed by the iteration plan. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NaNFlow
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open Values (Datum Number)
open Objects.DataViews (Encoding History Admits replay Bytes)
open Objects.TypedArrays (Witness Element)
open TypedArrayFamily (Factory Features floats)
open TypedNaNCopy (column count nan)
variable {e : Element} {f : Factory} {le half : Bool}
  {log : History} {a b : Witness} {s t : Bytes} {n i : Nat}
open TypedNaNCopy (Tokens lexAll parse verify Whole exactProduct total)
open TypedArrayFactoryComposition (build)
open TypedColumnPlans (writes)
open TypedStaticStore (record)
open Flow.Linear (fetch fetch_done isolate isolate_iff)
namespace Copy
variable {p : TypedNaNCopy.Program}

def extent (n : Nat) : Code Unit Number :=
  fetch (Compound.ArithmeticNumber.product (.ofNat count) (.ofNat n)) .done

theorem extent_iff : Trace (extent n) () (.ofNat (count*n)) () ↔ exactProduct n := by
  rw [Trace,Flow.VM.execution_iff,extent,fetch_done]
  exact ⟨And.left,fun h => ⟨h,rfl⟩⟩

def Trial (p : TypedNaNCopy.Program) (e : Element) (f : Factory) :=
  TypedNaNCopy.Float e ∧ match p with
  | .clone => ∀ le, Slicing e le
  | .duplicate factor offset first =>
      factor = 2 ∧ offset = 0 ∧ first = 0 ∧
      Trace (extent factor) () (.ofNat (count*factor)) () ∧
      Trace (extent e.bytes) () (.ofNat (count*e.bytes)) () ∧ ∀ le, Doubling e f le

theorem trial_iff : Trial p e f ↔ Whole p e f := by
  cases p with
  | clone => exact and_congr Iff.rfl (forall_congr' fun _ => slicing_iff)
  | duplicate =>
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr extent_iff (and_congr extent_iff (forall_congr' fun _ => doubling_iff))))))

def start (p : TypedNaNCopy.Program) (le : Bool) (f : Factory) (e : Element) : Code Unit Unit :=
  match p with
  | .clone => construct e le
  | .duplicate .. =>
    (build (.via total) e f).bind fun w =>
      (isolate [] (writes w le 0 (column count))).bind fun _ => .done ()

theorem start_ok (ok : Trial p e f) : Trace (start p le f e) () () () := by
  cases p with
  | clone =>
    have h : Slicing e le := ok.2 le
    obtain ⟨_,load,_⟩ := h.run
    exact initialized load
  | duplicate =>
    have h : Doubling e f le := ok.2.2.2.2.2.2 le
    obtain ⟨_,written,_⟩ := h.writes
    exact Flow.VM.execution_iff.mpr (Flow.Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp h.built,
      Flow.Runs.bind_iff.mpr ⟨_,_,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp written,rfl⟩,.done⟩⟩)

def Checked (p : TypedNaNCopy.Program) := Seeded ∧
  ∀ flags : Features, flags.immutable = false → ∀ half le,
    Rows (Trial p) (start p le) half (p.roster flags)

theorem checked_iff : Checked p ↔ TypedNaNCopy.Passed p := by
  constructor
  · rintro ⟨seed,rows⟩
    exact ⟨seeded_iff.mp seed,fun flags no half =>
      (rows_iff (fun _ _ => trial_iff) (fun _ _ => start_ok)).mp (rows flags no half false)⟩
  · rintro ⟨seed,rows⟩
    exact ⟨seeded_iff.mpr seed,fun flags no half _ =>
      (rows_iff (fun _ _ => trial_iff) (fun _ _ => start_ok)).mpr (rows flags no half)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedNaNCopy.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedNaNCopy.passBoth bind comment lex read checked mode)


end Copy

end JsProof.Test262.NaNFlow
