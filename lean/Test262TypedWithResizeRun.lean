import Test262TypedWithResizeDraft
import Test262TypedArrayResizeEntry

/-!
The argument conversion effects determine the resized source snapshot.
Normal copies iterate to the original length. The BigInt abrupt path
ends at the first missing value, with no room for a successful copy.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWithResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedArrays.Replacement (Plan Checked plan)
open TypedColumn (normalize Writes Normalized)
open TypedTracking (Shape Origin Transition Seen snap witness layout)
open TypedSetGate (isBig)
open TypedWith (Image Copied input)
open TypedSpan (Every every)
open TypedCallback.Read (nat increment)

open TypedArrayStates (target targetId bufferId)
open TypedSameType (Independent)

inductive Conclusion (a : Profile) (p : Program) (e : Element) (src : Snapshot) : Plan → Prop where
  | outside : p.result = .rangeError → Conclusion a p e src .range
  | success :
    expected e p.result = some ys →
    Copied src p.shape.count k p.replacement ys →
    Conclusion a p e src (.copy p.shape.count k p.replacement)
  | propagated :
    a = .draft → p.result = .typeError → p.shape.count = 3 →
    Draft.Interrupted src p.replacement →
    (∀ ys, ¬Copied src 3 0 p.replacement ys) →
    Conclusion a p e src (.copy p.shape.count 0 p.replacement)

variable {a : Profile} {p : Program} {e : Element} {q : Plan}
  {le : Bool} {h : Bytes}

def observed (p : Program) (e : Element) :=
  (∀ xs, p.before = some xs → xs = p.shape.initial e) ∧
  (∀ xs, p.after = some xs → xs = p.shape.final e)

theorem observations (ok : claims p e = true) : observed p e := by
  obtain ⟨before,after⟩ := Bool.and_eq_true_iff.mp ok
  constructor
  · rintro xs eq
    rw [eq] at before
    exact of_decide_eq_true before
  · rintro xs eq
    rw [eq] at after
    exact of_decide_eq_true after

theorem independent (e : Element) (n m : Nat) : Independent (witness e n) m :=
  ⟨show targetId ≠ TypedSpecies.resultId from by decide,
    show bufferId ≠ TypedSpecies.outputBuffer from by decide⟩

theorem concluded (legal : p.shape.fits) (done : Transition p.shape e le h)
    (ok : outcome a p e q = true) :
    Conclusion a p e (snap e p.shape.next le (p.shape.post e h).data) q := by
  cases q with
  | range => exact .outside (of_decide_eq_true ok)
  | copy n k v =>
    obtain ⟨form,selected⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨length,value⟩ := of_decide_eq_true form
    subst n v
    cases eq : expected e p.result with
    | some ys =>
      rw [eq] at selected
      exact .success eq (TypedWith.copied done.after (Nat.le_trans legal.1 legal.2.2)
        (independent _ _ _) (of_decide_eq_true selected))
    | none =>
      rw [eq] at selected
      obtain ⟨edition,error,old,now,position,big,encoded⟩ := of_decide_eq_true selected
      subst k
      have short : (p.shape.final e).length = 1 := (TypedTracking.count _ _ _).trans now
      have failed := Draft.interrupted done.after short (independent _ _ _) big encoded
      exact .propagated edition error old failed (fun _ => failed.excludes)

structure Run (a : Profile) (p : Program) (q : Plan) (e : Element) (le : Bool)
    (h : Bytes) : Prop where
  physical : Transition p.shape e le h
  method : TypedRange.Lookup "with" TypedWith.method (layout e) (.live (p.shape.count*e.bytes))
  validated :
    let t := (layout e).store (.live (p.shape.count*e.bytes))
    TypedArrays.validate t.slots t.load target = .normal (witness e p.shape.count)
  binding : current p start = (witness e p.shape.count).length ∧
    current p (resized p start) = (witness e p.shape.next).length
  buffer : (p.shape.post e h).size = p.shape.next*e.bytes ∧
    (p.shape.post e h).maximum = p.shape.maximum*e.bytes
  answer : Conclusion a p e (snap e p.shape.next le (p.shape.post e h).data) q

structure Called (a : Profile) (p : Program) (q : Plan) (e : Element) : Prop where
  size : TypedArrayFamily.own e .constructor (.named "BYTES_PER_ELEMENT") =
    some (.data (TypedArrayBrands.number e.bytes) false false false) ∧ e.bytes ≤ 8
  kind : TypedArrayWrite.isBig e = isBig p.family
  assertions : observed p e
  all : ∀ le, ∃ log, Origin p.shape e le log ∧
    ∀ pick, Admits pick log → Run a p q e le (replay pick log)

theorem called (ready : Selected a p q) (member : e ∈ kinds a p.family true) : Called a p q e := by
  have accepted := ready.each e member
  rw [accepts,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at accepted
  obtain ⟨⟨⟨big,ok⟩,claims⟩,out⟩ := accepted
  refine ⟨TypedArrayResize.widths e,big,observations claims,fun le => ?_⟩
  obtain ⟨log,origin⟩ := TypedTracking.initialized ready.legal ok le
  refine ⟨log,origin,fun pick valid => ?_⟩
  have next := origin.transfer valid
  exact ⟨next,TypedWith.lookup _ _,TypedTracking.validated _ _,
    ⟨(TypedTracking.sized _ _).symm,(TypedTracking.sized _ _).symm⟩,
    ⟨rfl,rfl⟩,concluded ready.legal next out⟩
end JsProof.Test262.TypedWithResize
