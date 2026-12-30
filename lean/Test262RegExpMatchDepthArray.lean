import Test262RegExpMatchDepthDeep

/-! The first argument is the expected nested array. Constructing the
RegExp literal and result for the second argument uses that same heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpMatchDepth
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpGroupView (factory)
open RegExpPairKeys (indices Indexed indexed)

def deep (qs : Expected) (e : RegExpMeasured.Expr) : Bool :=
  match expected qs with
  | some (a,h) =>
    match indices e h with
    | some (b,t) =>
      qs.length ≤ Arrays.maxLength && aligned t a b Assign.lengthKey qs.length &&
        entries t a b 0 qs
    | _ => false
  | _ => false

def Deep (qs : Expected) (e : RegExpMeasured.Expr) :=
  ∃ a h b t, RegExpIndexView.absentName.Read initial ∧ Arrays.Creates factory initial (cells qs) a h ∧
    Indexed e h b t ∧ qs.length ≤ Arrays.maxLength ∧
    Aligned t a b Assign.lengthKey qs.length ∧ Entries t a b 0 qs

theorem deep_equal (ok : deep qs e = true) : Deep qs e := by
  unfold deep at ok
  split at ok
  next a h built =>
    split at ok
    next b t call =>
      obtain ⟨both,items⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨small,size⟩ := Bool.and_eq_true_iff.mp both
      exact ⟨a,h,b,t,(created built).1,(created built).2,indexed call,
        of_decide_eq_true small,aligned_ok size,entries_ok items⟩
    next => cases ok
  next => cases ok


end JsProof.Test262.RegExpMatchDepth
