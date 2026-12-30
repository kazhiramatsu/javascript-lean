namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def checked : EmojiSets.Snapshot .v16 := emojiSetsSnapshot% "16" "Case0.body"
theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem spelled : body = checked.source := by kernel_rfl
theorem tested : checked.check = true := by kernel_rfl
theorem proved : ∀ strict, EmojiSets.Pass .v16 strict (script strict raw) :=
  EmojiSets.pass (s := checked) bind comment spelled tested

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
