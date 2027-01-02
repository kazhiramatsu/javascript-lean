import FlowForOfResizeBytes

/-!
Construct all ten initial slots with a fixed byte order. Each VM
write uses the element's own codec. The exactness lemma covers all
twelve kinds, including Float16, clamping and BigInt conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfResizeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open Objects.Resizable (Block)
open ForOf (Scalar Exit Pull Final)
open ForOf.Resize (Scenario start due completion)
open ForOfComposition (Execution Models Actions execute execute_eq)
variable {p : Scenario} {s t : World} {e : Element} {b k : Block}
  {n i : Nat} {r : Final World} {le : Bool}
open ForOf.Resize (Visits Ready Effect Seed initial array scalar load observed)
open TypedResizeComposition (adjust adjust_iff)
open TypedArrayResize (format)

open ForOf.Resize (Write conversion)
variable {h u : Bytes}

def put (e : Element) (le : Bool) (i : Nat) : Code Bytes Unit :=
  require (i < 10) <|
    fetch ((format e).encode (conversion e (i%128))) fun pair =>
      .read fun h => .write (((array e).span le i).write pair.1 h) (.done ())

theorem chosen (e : Element) (le : Bool) (h : Bytes) (inside : i < 10) :
    ∃ u, Trace (put e le i) h () u ∧ Write e le i h u := by
  obtain ⟨word,nan,enc,dec⟩ := ForOf.Resize.exact_at (ForOf.Resize.ten e) inside
  have width : (format e).width = (array e).kind.bytes := (TypedArrayResize.codec e).1
  let span := (array e).span le i
  have fit : word < 256^span.width := by
    change word < 256^(array e).kind.bytes
    rw [← width]
    exact (Objects.DataViews.Format.encoded enc).1
  have bytes := span.stores word h
  obtain ⟨_,ok⟩ := (array e).setRead le width inside enc dec h
  obtain ⟨w,flag,same,_,all⟩ := ok.effect
  cases Option.some.inj (enc.symm.trans same)
  refine ⟨span.write word h,?_,width,inside,⟨word,nan,enc,bytes,all⟩,?_⟩
  · rw [Trace,Flow.VM.execution_iff,put,require_iff,enc]
    exact ⟨inside,.read (.write .done)⟩
  · rw [Objects.TypedArrays.Fixed.get,ite_eq_left (show i < (array e).count from inside)]
    change (format e).decode (span.read (span.write word h)) = _
    rw [bytes.recovered,Nat.mod_eq_of_lt fit,dec]

def seed (e : Element) (le : Bool) : Nat → Code Bytes Unit
  | 0 => .done ()
  | n+1 => (seed e le n).bind fun _ => put e le n

theorem seeded (e : Element) (le : Bool) (h : Bytes) (bound : n ≤ 10) :
    ∃ u, Trace (seed e le n) h () u ∧ Seed e le n h u := by
  induction n with
  | zero => exact ⟨h,done_iff.mpr ⟨rfl,rfl⟩,.empty⟩
  | succ n ih =>
    obtain ⟨t,prior,bytes⟩ := ih (Nat.le_of_succ_le bound)
    obtain ⟨u,tr,w⟩ := chosen e le t bound
    exact ⟨u,then_iff.mpr ⟨t,prior,tr⟩,.step bytes w⟩

theorem seed_projection (tr : Trace (seed e le 10) h () u) : Seed e le 10 h u := by
  obtain ⟨_,built,ok⟩ := seeded e le h (Nat.le_refl _)
  cases (AnnexEvalComposition.unique tr built).2;exact ok

end JsProof.Test262.ForOfResizeComposition
