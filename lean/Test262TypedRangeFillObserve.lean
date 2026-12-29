import Test262TypedRangeFillWrites

/-!
Composition with TypedSetStore.Applied gives ordered writes and
arbitrary valid byte histories, with the same witness before and
after. The final indexed reads use the real typed array fetch path.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeFill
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

open TypedRange (operations Lookup method filler copy_lookup fill_lookup Roster roster)
open TypedSetTables (Supply Initialized view)
open TypedSetGate (layout)

open TypedRange (bounded digit supported machine)
open TypedSetStore (Edits Edit image Applied)
open TypedColumn (lane normalize)
open DataViews (History Admits replay)

open TypedRange (Indexed indexed)
open TypedSetTables (initialized)

def feasible (k : Family) (how : Supply) (xs : Column) :=
  decide (k ≠ .all) && how.support .mutable xs && xs.all (fun x => bounded k x 11)

def expected (k : Family) (xs ys : Column) (x : Datum) (first last : Nat) :=
  bounded k x 11 && decide (first+(last-first) ≤ xs.length) &&
    decide (image xs (edits x first (last-first)) = ys)

def Answer (w : Witness) (xs ys : Column) (x : Datum) (i j : Nat) :=
  Written x i (j-i) (edits x i (j-i)) ∧
  ∀ le, ∃ log, Applied w le xs (edits x i (j-i)) log ∧
    w.length = some ys.length ∧
    ∀ pick, Admits pick log → Indexed w le (replay pick log) ys

variable {k : Family} {xs ys : Column} {e : Element} {f : Factory}
  {half : Bool} {flags : Features} {how : Supply} {x : Datum} {i j : Nat}

theorem ready (ok : feasible k how xs = true) (seen : e ∈ k.elements half)
    (visit : f ∈ factories .mutable flags) (le : Bool) :
    ∃ h, Initialized how xs e f le h := by
  obtain ⟨a,cells⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨family,support⟩ := Bool.and_eq_true_iff.mp a
  refine initialized (flags:=flags) (policy:=.mutable) support ?_ visit le
  exact (checked_all _ _).mpr fun _ hit =>
    TypedRange.digit (of_decide_eq_true family) seen ((checked_all _ _).mp cells _ hit)

theorem applied {w : Witness} {le : Bool} {es : Edits} {log : History}
    (run : Applied w le xs es log) (same : image xs es = ys) :
    w.length = some ys.length ∧ ∀ pick, Admits pick log → Indexed w le (replay pick log) ys := by
  subst ys
  have state := run.readable
  exact ⟨state.size,fun pick accepted => indexed state.size state.small (state.all pick accepted)⟩

theorem written_result (ok : feasible k how xs = true) (seen : e ∈ k.elements half)
    (visit : f ∈ factories .mutable flags) (result : expected k xs ys x i j = true) :
    Answer (view how xs e f) xs ys x i j := by
  obtain ⟨a,values⟩ := Bool.and_eq_true_iff.mp ok
  have single := of_decide_eq_true (Bool.and_eq_true_iff.mp a).1
  obtain ⟨input,same⟩ := Bool.and_eq_true_iff.mp result
  obtain ⟨cast,bound⟩ := Bool.and_eq_true_iff.mp input
  refine ⟨written _ _ _,fun le => ?_⟩
  obtain ⟨_,built⟩ := ready ok seen visit le
  have checked : TypedSetStore.check e xs (edits x i (j-i)) = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true (initial single seen values),
      run_ready (stored single seen cast) (of_decide_eq_true bound)⟩
  obtain ⟨log,run⟩ := TypedSetStore.applyAll _ built.small built.size checked le
  exact ⟨log,run,applied run (of_decide_eq_true same)⟩

def Row.outcome (r : Row) (k : Family) : Option (Outcome (List TypedRange.Event) Plan) → Bool
  | some (.normal (.fill x a b),_) => TypedRangeFill.expected k r.input r.expected x a b
  | _ => false

def Row.check (r : Row) (k : Family) :=
  feasible k r.how r.input &&
  r.outcome k (prepare (machine k r.input.length) TypedRange.start r.request)

def Visit (r : Row) (k : Family) (e : Element) (f : Factory) :=
  let w := view r.how r.input e f
  Lookup "fill" filler (layout r.input e (r.how.select f)) w.capacity ∧
  (∀ le, ∃ h, Initialized r.how r.input e f le h) ∧
  ∃ x a b t, Runs (operations (fun _ => w.length) TypedRange.ordinary (isBig k))
      TypedRange.start r.request (.normal (.fill x a b),t) ∧
    Answer w r.input r.expected x a b

theorem visit {r : Row} (ok : r.check k = true) (seen : e ∈ k.elements half)
    (made : f ∈ factories .mutable flags) : Visit r k e f := by
  obtain ⟨source,answer⟩ := Bool.and_eq_true_iff.mp ok
  have initial := ready source seen made
  obtain ⟨_,built⟩ := initial false
  refine ⟨fill_lookup _ _,initial,?_⟩
  cases out : prepare (machine k r.input.length) TypedRange.start r.request with
  | none => rw [out] at answer;cases answer
  | some pair =>
    rw [out] at answer
    obtain ⟨status,t⟩ := pair
    cases status with
    | normal plan =>
      cases plan with
      | fill d a b =>
        refine ⟨d,a,b,t,?_,written_result source seen made answer⟩
        rw [built.size]
        exact TypedArrays.Ranges.runs_iff.mp out
      | copyWithin => cases answer
    | _ => cases answer
end JsProof.Test262.TypedRangeFill
