namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedImmutableSet.Staged.Certificate body :=
  typedImmutableSetSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem proved : TypedImmutableSet.Staged.Pass true (script true raw) :=
  TypedImmutableSet.Staged.passOne proposal true (by kernel_rfl) bind comment

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
