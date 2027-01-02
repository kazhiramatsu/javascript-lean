namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArraySortPair.Tokens × ArraySortPair.Program :=
  arraySortPairSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArraySortPair.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArraySortPair.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArraySortPair.verify false proposal.2 = true := by kernel_rfl
theorem proved : ArraySortPair.Pass false false (script false raw) :=
  ArraySortPair.passOne bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (W Q R : Type) (sys : JsProof.Flow.System W Q R) (s : W),
    Accepted sys s ArraySortPair.lexAll ArraySortPair.parse false (script false raw)
      (SortQueries.Seen false) :=
  fun _ _ _ sys s =>
    ((SortQueries.file (sys := sys) (world := s)).mp proved).2

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
