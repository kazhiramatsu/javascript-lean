namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArrayFlat.Tokens × ArrayFlat.Program :=
  arrayFlatStrictSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayFlat.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayFlat.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArrayFlat.verify .strict proposal.2 = true := by kernel_rfl
theorem proved : ArrayFlat.Pass .strict true (script true raw) :=
  ArrayFlat.passStrict bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ArrayFlat.Pass .strict true (script true raw) ∧
    ArraySegment.Client ArrayFlat.lexAll ArrayFlat.parse
      (fun _ => some ArrayFlat.initial) (FlatCalls.program .strict)
      true (script true raw) header body proposal.2 :=
  ⟨proved,
    ArraySegment.client true bind comment lex parse
      (FlatCalls.replay (f := .strict) proposal.2 evaluated)⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
