namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × JSONRawWrite.Program := jsonRawWriteSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : JSONRawWrite.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : JSONRawWrite.parse proposal.1 = some proposal.2 := by kernel_rfl
def entries0 := proposal.2
theorem group0 : JSONRawWrite.check (entries0.take 2) = true := by kernel_rfl
def entries1 := entries0.drop 2
theorem group1 : JSONRawWrite.check (entries1.take 2) = true := by kernel_rfl
def entries2 := entries1.drop 2
theorem group2 : JSONRawWrite.check (entries2.take 2) = true := by kernel_rfl
def entries3 := entries2.drop 2
theorem group3 : JSONRawWrite.check (entries3.take 2) = true := by kernel_rfl
def entries4 := entries3.drop 2
theorem group4 : JSONRawWrite.check (entries4.take 2) = true := by kernel_rfl
def entries5 := entries4.drop 2
theorem group5 : JSONRawWrite.check (entries5.take 2) = true := by kernel_rfl
def entries6 := entries5.drop 2
theorem group6 : JSONRawWrite.check (entries6.take 2) = true := by kernel_rfl
def entries7 := entries6.drop 2
theorem group7 : JSONRawWrite.check (entries7.take 2) = true := by kernel_rfl
def entries8 := entries7.drop 2
theorem lastGroup : JSONRawWrite.check entries8 = true := by kernel_rfl
theorem accepted : JSONRawWrite.check proposal.2 = true := by
  apply JSONRawWrite.splitRows 2 entries0 group0
  apply JSONRawWrite.splitRows 2 entries1 group1
  apply JSONRawWrite.splitRows 2 entries2 group2
  apply JSONRawWrite.splitRows 2 entries3 group3
  apply JSONRawWrite.splitRows 2 entries4 group4
  apply JSONRawWrite.splitRows 2 entries5 group5
  apply JSONRawWrite.splitRows 2 entries6 group6
  apply JSONRawWrite.splitRows 2 entries7 group7
  exact lastGroup
theorem proved : ∀ strict, JSONRawWrite.Pass strict (script strict raw) :=
  JSONRawWrite.pass bind comment lex parse accepted

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
