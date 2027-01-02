namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedSort.Tokens × TypedSort.Program :=
  typedSortValuesSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedSort.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedSort.parse .values proposal.1 = some proposal.2 := by kernel_rfl
theorem item0 : TypedSort.headOK (TypedSort.suffix proposal.2.batches 0) = true := by kernel_rfl
theorem item1 : TypedSort.headOK (TypedSort.suffix proposal.2.batches 1) = true := by kernel_rfl
theorem item2 : TypedSort.headOK (TypedSort.suffix proposal.2.batches 2) = true := by kernel_rfl
theorem item3 : TypedSort.headOK (TypedSort.suffix proposal.2.batches 3) = true := by kernel_rfl
theorem item4 : TypedSort.headOK (TypedSort.suffix proposal.2.batches 4) = true := by kernel_rfl
theorem item5 : TypedSort.headOK (TypedSort.suffix proposal.2.batches 5) = true := by kernel_rfl
theorem endInput : TypedSort.suffix proposal.2.batches 6 = [] := by kernel_rfl
theorem evaluated : TypedSort.verify .values proposal.2 = true :=
  TypedSort.assembled ⟨by kernel_rfl,by kernel_rfl⟩ item0 item1 item2 item3 item4 item5 endInput
theorem proved : ∀ strict, TypedSort.Pass .values strict (script strict raw) :=
  TypedSort.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, TypedSortComposition.Pass .values strict (script strict raw) :=
  fun mode => TypedSortComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
