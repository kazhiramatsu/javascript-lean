namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : KeyedRecord.Tokens × KeyedRecord.Program :=
  keyedRecordSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : KeyedRecord.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : KeyedRecord.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.both = true := by kernel_rfl
theorem proved : ∀ strict, KeyedRecord.Pass strict (script strict raw) :=
  KeyedRecord.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, KeyedRecordComposition.Pass strict (script strict raw) :=
  fun mode => KeyedRecordComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
