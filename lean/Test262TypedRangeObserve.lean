import Test262TypedRangeSource

/-!
A successful claim returns the original typed array. Its length
and all indexed reads on the resulting store match the expected list.
A failure to normalize a row never discharges an assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRange
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot exactCell)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Ranges (Request Plan Ops Runs prepare live original)
open TypedSetGate (isBig)
open ArrayRange (Copy)

open TypedSetTables (Initialized view)
open TypedSetCopy (Contents)
open TypedSetGate (layout)
open TypedArrays.Ranges (copy copy_read copy_placed Changed)

def Indexed (w : Witness) (le : Bool) (h : Bytes) (ys : Column) :=
  ∀ i x, atIndex ys i = some x → ∀ (S : Type) (fn : Calls S) (heap : Heap S) (fuel : Nat),
    TypedArrayIndex.fetch fn ⟨w,le,h⟩ heap (Assign.indexKey i) (.object w.id) fuel =
      some (.normal (.primitive x),heap)

theorem indexed {w : Witness} {le : Bool} {h : Bytes} {ys : Column}
    (size : w.length = some ys.length) (small : ys.length ≤ 10)
    (ok : Contents w le h ys) : Indexed w le h ys := by
  intro i x present S fn heap fuel
  have inside := TypedArrayIndex.in_range.mp ⟨_,present⟩
  have key := TypedSearch.key_proof (Nat.lt_of_lt_of_le inside small)
  have valid := key.valid _ _ size inside
  have result := (TypedArrayIndex.present (a:=⟨w,le,h⟩) key.canonical valid heap fuel).2.2
  rw [result,ok i x present]

theorem copied {xs ys : Column} {w : Witness} {c : Copy} {len : Nat} {le : Bool} {h : Bytes}
    (before : Contents w le h xs) (seen : coordinates xs c (live c len) 0 ys = true) :
    Contents w le (copy w.view c len h) ys := by
  intro i v hit
  have source := coordinates_read seen hit
  rw [Nat.zero_add] at source
  refine Eq.trans ?_ (before _ _ source)
  unfold Snapshot.value
  exact congrArg (format w.view.element).decode (copy_read w.view c len h le i)

def Row.answer (r : Row) : Option (Outcome (List Event) Plan) → Bool
  | some (.normal (.copyWithin c len),_) =>
    decide (len = r.input.length ∧ r.expected.length = r.input.length) &&
    coordinates r.input c (live c len) 0 r.expected
  | _ => false

def Row.check (r : Row) (k : Family) :=
  supported k r.input && r.answer (prepare (machine k r.input.length) start r.request)

structure Observation (w : Witness) (xs ys : Column) (c : Copy)
    (le : Bool) (h t : Bytes) : Prop where
  initial : Contents w le h xs
  bitwise : Changed w.view c h (live c xs.length) t
  sameLength : w.length = some ys.length
  reads : Indexed w le t ys

def Successful (r : Row) (k : Family) (e : Element) (f : Factory) :=
  let w := view .factory r.input e f
  Lookup "copyWithin" method (layout r.input e f) w.capacity ∧
  ∀ le, ∃ h c last,
    Initialized .factory r.input e f le h ∧
    Runs (operations (fun _ => w.length) ordinary (isBig k)) start r.request
      (.normal (.copyWithin c r.input.length),last) ∧
    Observation w r.input r.expected c le h (copy w.view c r.input.length h)

theorem successful {r : Row} {k : Family} {e : Element} {half : Bool} {f : Factory}
    {flags : Features} (ok : r.check k = true) (seen : e ∈ k.elements half)
    (visit : f ∈ factories .mutable flags) : Successful r k e f := by
  obtain ⟨source,answer⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨copy_lookup _ _,fun le => ?_⟩
  obtain ⟨h,built⟩ := stock source seen visit le
  cases outcome : prepare (machine k r.input.length) start r.request with
  | none => rw [outcome] at answer;cases answer
  | some out =>
    rw [outcome] at answer
    obtain ⟨endState,t⟩ := out
    cases endState with
    | normal plan =>
      cases plan with
      | copyWithin c n =>
        obtain ⟨sizes,matched⟩ := Bool.and_eq_true_iff.mp answer
        obtain ⟨rfl,same⟩ := of_decide_eq_true sizes
        refine ⟨h,c,t,built,?_,built.exact,copy_placed _ _ _ _,?_,?_⟩
        · rw [built.size]
          exact TypedArrays.Ranges.runs_iff.mp outcome
        · rw [same];exact built.size
        · apply indexed _ _ (copied built.exact matched)
          · rw [same];exact built.size
          · rw [same];exact built.small
      | fill => cases answer
    | _ => cases answer
end JsProof.Test262.TypedRange
