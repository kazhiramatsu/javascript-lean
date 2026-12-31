import Test262SmTypedTiesConstant
import Test262SmTypedBridge

/-!
Build the Int32Array from a numeric array literal, perform either constant callback on the implementation's comparison schedule and inspect two actual numeric properties. The result is independent of byte order and permitted encodings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedTies
open Objects
open Values (Number Datum)
open GeneratorMeta (num V unpack repack guarded)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take)
open TypedArrays.Order (Allowed Query Access compareAll InOrder)
open ByteConversions (Column atIndex)
open DataViews (Admits History Update)
open TypedArrayStates (target)

open SmTypedBridge (w built Exact exactColumn exact_iff populate)
open TypedSort (Opens Completes snap)
open SmTypedInput (layout width)
open AsyncFromSync (tight numberToken)

structure Row where
  source : Column
  body : Body
  first : Datum
  second : Datum
  deriving Lean.ToExpr

def check (r : Row) := exactColumn r.source &&
  decide (atIndex r.source 0 = some r.first ∧ atIndex r.source 1 = some r.second)

def Shows (source : Column) (a : TypedArrayIndex.Snapshot) (i : Nat) (expected : Datum) :=
  ∃ value, atIndex source i = some value ∧ TypedWith.fetches a i value ∧
    Harness.same value expected = true

theorem shows (observed : TypedWith.Image a xs) :
    Shows xs a i v ↔ atIndex xs i = some v := by
  constructor
  · rintro ⟨value,seen,_,same⟩
    exact ((Harness.same_iff ..).mp same) ▸ seen
  · intro eq
    exact ⟨v,eq,observed.cells i v eq,(Harness.same_iff ..).mpr rfl⟩

structure Executed (r : Row) (le : Bool) (s t : History) : Prop where
  input : built r.source le s
  runs : Completes (w r.source) le .zero r.source r.source s t (.normal target)
  available : Admits Update.word t
  each : ∀ pick, Admits pick t →
    let a := snap (w r.source) le t pick
    Shows r.source a 0 r.first ∧ Shows r.source a 1 r.second

structure Verified (r : Row) : Prop where
  literal : Exact r.source
  ctor : TypedArrayIndexRealm.Bound .int32
  start : Opens .zero (layout .int32 r.source) (width .int32 r.source)
  compares : ∀ qs, Allowed r.source qs →
    (∀ q ∈ qs, Compared r.body q) ∧
      (∀ (S : Type) (f : Access S) (seed : S),
        compareAll rank f seed qs = some (List.replicate qs.length true,seed))
  run : ∀ le, ∃ s t, Executed r le s t

theorem check_iff : check r = true ↔ Verified r := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq,exact_iff]
  constructor
  · rintro ⟨literal,x,y⟩
    have fit := TypedArraySetup.in_bounds (Bool.and_eq_true_iff.mp literal.2.sizes).1 .passthrough
    refine ⟨literal,TypedArrayIndexRealm.bound _,TypedSort.opens _ fit,
      fun qs _ => schedules _ qs,?_⟩
    intro le
    obtain ⟨s,prior⟩ := literal.2.writes le
    obtain ⟨t,sorted⟩ := TypedSort.reorder (populate literal prior)
      (unchanged r.source) prior.normalized
    refine ⟨s,t,prior,.self sorted,sorted.admissible,?_⟩
    intro pick adm
    have img := sorted.returned.image pick adm
    exact ⟨(shows img).mpr x,(shows img).mpr y⟩
  · intro h
    obtain ⟨s,t,run⟩ := h.run true
    have seen := run.each _ run.available
    have img := run.runs.identity.2.returned.image _ run.available
    exact ⟨h.literal,(shows img).mp seen.1,(shows img).mp seen.2⟩

theorem Executed.anyResult {r le s t} (_ok : Executed r le s t) {ys out u}
    (other : Completes (w r.source) le .zero r.source ys s u out) :
    out = .normal target ∧ ys = r.source :=
  ⟨other.identity.1,all_equal _ _ other.identity.2.permutation⟩

end JsProof.Test262.SmTypedTies
