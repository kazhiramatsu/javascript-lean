namespace Case0

def header := include_str "Case0.header"
def proposal : ArrayRatings.Source × ArrayRatings.Tokens × ArrayRatings.Target :=
  arrayRatingsSnapshot% "Case0.body"
-- Echo the same bytes that occur in the theorem. The harness compares
-- this string with the complete pinned Test262 source.
def raw := header ++ proposal.1.body
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayRatings.lexAll proposal.1.tail = .ok proposal.2.1 := by kernel_rfl
theorem parse : ArrayRatings.parse proposal.2.1 = some proposal.2.2 := by kernel_rfl
theorem evaluated : ArrayRatings.verify proposal.1.blocks proposal.2.2 = true := by kernel_rfl
theorem proved : ∀ strict, ArrayRatings.Pass strict (script strict raw) :=
  ArrayRatings.passBoth (s := proposal.1) comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W Q R : Type) (sys : JsProof.Flow.System W Q R) (s : W),
    ∃ header, ∃ source : ArrayRatings.Source, (script strict raw) = script strict (header ++ source.body) ∧
      headerGrammar header = true ∧
      JsProof.Flow.wp sys (decode ArrayRatings.lexAll ArrayRatings.parse source.tail) (fun c t => t = s ∧ SortRatings.Seen source.blocks c) s :=
  fun strict _ _ _ sys s =>
    (SortRatings.file (sys := sys) (s := s)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
