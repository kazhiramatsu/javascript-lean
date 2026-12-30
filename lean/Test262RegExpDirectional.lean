import Test262RegExpDirectionalRead

/-! Complete Script check for nested RegExp assertions and captures across directions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpDirectional
/-- Reassemble independently checked runs without evaluating the entire
Script under one kernel reduction. The suffix is never discarded. -/
theorem join_checks {xs : Program} {n : Nat}
    (first : every (xs.take n) = true) (next : every (xs.drop n) = true) :
    every xs = true := by
  have pieces (a b : Program) (left : every a = true) (right : every b = true) :
      every (a ++ b) = true := by
    induction a with
    | nil => exact right
    | cons r rs ih =>
      obtain ⟨yes,more⟩ := Bool.and_eq_true_iff.mp left
      exact Bool.and_eq_true_iff.mpr ⟨yes,ih more⟩
  have result := pieces _ _ first next
  rw [List.take_append_drop] at result
  exact result

theorem checked_all {xs : Program}
    (nonempty : (!xs.isEmpty) = true) (good : every xs = true) :
    check xs = true := Bool.and_eq_true_iff.mpr ⟨nonempty,good⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Verified p

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : RegExpScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) : Pass strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.RegExpDirectional
