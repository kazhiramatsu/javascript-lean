namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArraySortInvalid.Tokens × ArraySortInvalid.Program :=
  arraySortInvalidSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArraySortInvalid.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArraySortInvalid.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArraySortInvalid.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ArraySortInvalid.Pass strict (script strict raw) :=
  ArraySortInvalid.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W Q R : Type) (sys : JsProof.Flow.System W Q R) (s : W),
    Accepted sys s ArraySortInvalid.lexAll ArraySortInvalid.parse strict (script strict raw)
      SortInvalid.Seen :=
  fun strict _ _ _ sys s =>
    (SortInvalid.file (sys := sys) (s := s)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
