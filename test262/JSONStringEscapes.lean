namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × JSONStringEscapes.Program × JsProof.Values.Text := jsonStringEscapesSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : JSONStringEscapes.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : JSONStringEscapes.parse proposal.1 = some proposal.2.1 := by kernel_rfl
def program := proposal.2.1
def text := proposal.2.2
theorem expected : JSONStringEscapes.expected program = text := by kernel_rfl
theorem writes : (JSONStringEscapes.produce program text).isSome = true := by kernel_rfl
def entries0 := program.entries
theorem group0 : JSONStringEscapes.loop text program.count (entries0.take 2) = true := by kernel_rfl
def entries1 := entries0.drop 2
theorem group1 : JSONStringEscapes.loop text program.count (entries1.take 2) = true := by kernel_rfl
def entries2 := entries1.drop 2
theorem group2 : JSONStringEscapes.loop text program.count (entries2.take 2) = true := by kernel_rfl
def entries3 := entries2.drop 2
theorem group3 : JSONStringEscapes.loop text program.count (entries3.take 2) = true := by kernel_rfl
def entries4 := entries3.drop 2
theorem group4 : JSONStringEscapes.loop text program.count (entries4.take 2) = true := by kernel_rfl
def entries5 := entries4.drop 2
theorem group5 : JSONStringEscapes.loop text program.count (entries5.take 2) = true := by kernel_rfl
def entries6 := entries5.drop 2
theorem group6 : JSONStringEscapes.loop text program.count (entries6.take 2) = true := by kernel_rfl
def entries7 := entries6.drop 2
theorem group7 : JSONStringEscapes.loop text program.count (entries7.take 2) = true := by kernel_rfl
def entries8 := entries7.drop 2
theorem group8 : JSONStringEscapes.loop text program.count (entries8.take 2) = true := by kernel_rfl
def entries9 := entries8.drop 2
theorem group9 : JSONStringEscapes.loop text program.count (entries9.take 2) = true := by kernel_rfl
def entries10 := entries9.drop 2
theorem group10 : JSONStringEscapes.loop text program.count (entries10.take 2) = true := by kernel_rfl
def entries11 := entries10.drop 2
theorem group11 : JSONStringEscapes.loop text program.count (entries11.take 2) = true := by kernel_rfl
def entries12 := entries11.drop 2
theorem group12 : JSONStringEscapes.loop text program.count (entries12.take 2) = true := by kernel_rfl
def entries13 := entries12.drop 2
theorem group13 : JSONStringEscapes.loop text program.count (entries13.take 2) = true := by kernel_rfl
def entries14 := entries13.drop 2
theorem group14 : JSONStringEscapes.loop text program.count (entries14.take 2) = true := by kernel_rfl
def entries15 := entries14.drop 2
theorem group15 : JSONStringEscapes.loop text program.count (entries15.take 2) = true := by kernel_rfl
def entries16 := entries15.drop 2
theorem lastGroup : JSONStringEscapes.loop text program.count entries16 = true := by kernel_rfl
theorem accepted : JSONStringEscapes.check program = true := by
  apply JSONStringEscapes.checked expected writes
  apply JSONStringEscapes.splitLoop 2 entries0 group0
  apply JSONStringEscapes.splitLoop 2 entries1 group1
  apply JSONStringEscapes.splitLoop 2 entries2 group2
  apply JSONStringEscapes.splitLoop 2 entries3 group3
  apply JSONStringEscapes.splitLoop 2 entries4 group4
  apply JSONStringEscapes.splitLoop 2 entries5 group5
  apply JSONStringEscapes.splitLoop 2 entries6 group6
  apply JSONStringEscapes.splitLoop 2 entries7 group7
  apply JSONStringEscapes.splitLoop 2 entries8 group8
  apply JSONStringEscapes.splitLoop 2 entries9 group9
  apply JSONStringEscapes.splitLoop 2 entries10 group10
  apply JSONStringEscapes.splitLoop 2 entries11 group11
  apply JSONStringEscapes.splitLoop 2 entries12 group12
  apply JSONStringEscapes.splitLoop 2 entries13 group13
  apply JSONStringEscapes.splitLoop 2 entries14 group14
  apply JSONStringEscapes.splitLoop 2 entries15 group15
  exact lastGroup
theorem proved : ∀ strict, JSONStringEscapes.Pass strict (script strict raw) :=
  JSONStringEscapes.pass bind comment lex parse accepted

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w
      JSONStringEscapes.lexAll JSONStringEscapes.parse strict (script strict raw)
      JSONEscapesFile.Evidence :=
  fun strict _ w => (JSONEscapesFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
