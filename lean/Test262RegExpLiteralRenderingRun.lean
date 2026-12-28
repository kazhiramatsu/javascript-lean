import Test262RegExpLiteralRenderingStep

/-! A direct run checks every statement. The alternate run reaches
a false SameValue comparison or a taken throw branch at the first
statement. No later expressions are evaluated on that path. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLiteralRendering
open Objects
open Values (Text)
open RegExpRenderingChoice (unchanged escaped)
open StringScripts (World)

structure Program where
  first : Row
  rest : List Row
  deriving Lean.ToExpr

def run : World → List Row → Option World
  | t,[] => some t
  | t,r :: rs => do run (← step t r) rs

inductive Ran : World → List Row → World → Prop where
  | endRows : Ran h [] h
  | more : Step h r t → Ran t rs u → Ran h (r :: rs) u

theorem executed (ok : run h rs = some u) : Ran h rs u := by
  induction rs generalizing h with
  | nil => cases ok;exact .endRows
  | cons r rs ih =>
    rw [run] at ok
    obtain ⟨_,first,later⟩ := Assign.bind_some_iff.mp ok
    exact .more (stepped first) (ih later)

inductive Failed : Row → Prop where
  | sameValue : r.branch = .assertion → r.answer escaped.render ≠ r.expected → Failed r
  | thrown : r.branch = .guarded message → r.answer escaped.render ≠ r.expected → Failed r

def check (p : Program) :=
  (run RegExpQuote.initial (p.first :: p.rest)).isSome &&
    decide (p.first.answer escaped.render ≠ p.first.expected)

def Verified (p : Program) :=
  (∃ t, Ran RegExpQuote.initial (p.first :: p.rest) t) ∧ Failed p.first ∧
    RegExpRenderingChoice.Ambiguous p.first.pattern

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  obtain ⟨ran,ne⟩ := Bool.and_eq_true_iff.mp ok
  have differs := of_decide_eq_true ne
  cases result : run RegExpQuote.initial (p.first :: p.rest) with
  | none => rw [result] at ran;cases ran
  | some t =>
    have seen := executed result
    refine ⟨⟨t,seen⟩,?_,?_⟩
    · cases tag : p.first.branch with
      | assertion => exact .sameValue tag differs
      | guarded => exact .thrown tag differs
    · cases seen with
      | more one _ =>
        obtain ⟨_,_,_,direct,alternate⟩ := one.evaluated
        exact RegExpRenderingChoice.ambiguous p.first.original direct alternate
          (fun eq => differs (eq.trans one.direct)) rfl

theorem normal_only (ok : Verified p) :
    p.first.answer unchanged.render = p.first.expected ∧
      p.first.answer escaped.render ≠ p.first.expected := by
  obtain ⟨⟨_,done⟩,failed,_⟩ := ok
  cases done with
  | more first _ =>
    refine ⟨first.direct,?_⟩
    cases failed with
    | sameValue _ ne | thrown _ ne => exact ne

end JsProof.Test262.RegExpLiteralRendering
