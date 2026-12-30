namespace Case0

def header := include_str "Case0.header"
def checked : EmojiSets.Snapshot .v17 := emojiSetsSnapshot% "17" "Case0"
def body := checked.source
def raw := header ++ body
theorem bind : raw = header ++ body := rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem spelled : body = checked.source := rfl
theorem tested : checked.check = true := by kernel_rfl
theorem proved : ∀ strict, EmojiSets.Pass .v17 strict (script strict raw) :=
  EmojiSets.pass (s := checked) bind comment spelled tested

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
