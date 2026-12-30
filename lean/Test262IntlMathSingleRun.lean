import Test262IntlMathSingleRead
import Test262IntlMathSingleParts
import Test262IntlMathSingleEffect

/-!
Correspondence for missing arguments and the conversion tables. The only shape assumption is the one-element NaN array expected by the default-parameter parts script. Other calls are parametric over all stable default rendering patterns. The part and callback heaps are fresh projections disjoint from the counter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlMathSingle
open Values Objects


open Intl.MathSingle
open Intl.MathRange (Amount render record)
open IntlRangeErrors (Setup)
open IntlMathRange (amount)
open IntlLocaleRange (codec)
open ArrayJoin (item)

def check (r : Row) :=
  match amount codec r.1, amount codec r.2 with
  | some a,some b => decide (a = b)
  | _,_ => false

def verify (single : Bool) : Program → Bool
  | .defaults parts => decide (parts = single)
  | .table _ xs => !single && !xs.isEmpty && decide (xs.length ≤ Arrays.maxLength) && xs.all check

def Matched (parts : Bool) (a : Amount) :=
  ∀ data : Pattern, if parts then Observed true ((data.partition a).map record)
    else (render (data.partition a)).length ≤ 9007199254740991

theorem matched (parts a) : Matched parts a := by
  intro data
  cases parts
  · exact data.room a
  · exact observed data a true

def Related (parts : Bool) (r : Row) :=
  ∃ a, (∀ h, Sent parts h [.primitive r.1] a h ∧ Sent parts h [.primitive r.2] a h) ∧
    Matched parts a

theorem related {r : Row} (ok : check r = true) (parts) : Related parts r := by
  unfold check at ok
  cases first : amount codec r.1 with
  | none => rw [first] at ok;cases ok
  | some a =>
    cases second : amount codec r.2 with
    | none => rw [first,second] at ok;cases ok
    | some b =>
      rw [first,second] at ok
      have eq : a = b := of_decide_eq_true ok
      cases eq
      exact ⟨a,fun h => ⟨scalar parts h first,scalar parts h second⟩,matched _ _⟩

theorem compared {xs : List Row} {i r} (all : xs.all check = true)
    (seen : item xs i = some r) (parts) : Related parts r := by
  induction xs generalizing i with
  | nil => cases seen
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at all
    cases i with
    | zero => cases seen;exact related all.1 _
    | succ i => exact ih all.2 seen

structure Rows (parts : Bool) (xs : List Row) : Prop where
  populated : xs.isEmpty = false
  each : Visited xs
  assertions : ∀ i r, item xs i = some r → AtRow xs i r ∧ Related parts r
  effect : Counted parts
  same : Matched parts (.integer 1)

def ExactNaN :=
  ∀ d : Pattern, d.singleNaN →
    Observed false ((d.partition .nan).map record) ∧
    d.partition .nan = [(Intl.Options.ascii "nan",render (d.partition .nan))] ∧
    Observed false [record (Intl.Options.ascii "nan",render (d.partition .nan))]

theorem exactNaN : ExactNaN := by
  intro d one
  have exactPart := nan_render one
  have done := observed d .nan false
  refine ⟨done,exactPart,?_⟩
  rw [exactPart] at done
  exact done

structure Defaults (parts : Bool) : Prop where
  nan : ∀ h, Sent false h [num .nan] .nan h
  omitted : ∀ h, Sent parts h [] .nan h
  undefined : ∀ h, Sent parts h [.undef] .nan h
  result : if parts then ExactNaN else Matched false .nan

theorem defaults_ok (parts : Bool) : Defaults parts := by
  refine ⟨fun h => scalar false h rfl,fun h => sent parts (IntlMathRange.amount_ok
    (d:=.undef) (ops:=ops) rfl h),fun h => scalar parts h rfl,?_⟩
  cases parts
  · exact matched _ _
  · exact exactNaN

structure Passed (single : Bool) (p : Program) : Prop where
  receiver : Setup.Prepared .number
  sameFormat : ∀ h proto fn, Cached h proto fn
  observation : match p with
    | .defaults parts => parts = single ∧ Defaults parts
    | .table parts xs => single = false ∧ Rows parts xs

theorem verified {single p} (ok : verify single p = true) : Passed single p := by
  refine ⟨Setup.prepared _,cached,?_⟩
  cases p with
  | defaults parts => exact ⟨of_decide_eq_true ok,defaults_ok parts⟩
  | table parts xs =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      Bool.not_eq_true',Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨route,nonempty⟩,small⟩,checks⟩ := ok
    exact ⟨route,nonempty,visited (of_decide_eq_true small),
      fun _ _ seen => ⟨bound seen,compared checks seen parts⟩,counted parts,matched _ _⟩

end JsProof.Test262.IntlMathSingle
