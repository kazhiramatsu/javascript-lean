namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedImmutableSet.Staged.Certificate body :=
  typedImmutableSetSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem diagnostic : TypedImmutableSetFirst.Difference false (script false raw) :=
  TypedImmutableSetFirst.diagnostic proposal false (by kernel_rfl) bind comment (by kernel_rfl)

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
