namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArraySpliceWrites.Tokens × ArraySpliceWrites.Program :=
  arraySpliceWritesSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArraySpliceWrites.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArraySpliceWrites.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArraySpliceWrites.verify false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ArraySpliceWrites.Pass false strict (script strict raw) :=
  ArraySpliceWrites.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W Q R : Type) (sys : JsProof.Flow.System W Q R) (s : W),
    Accepted sys s ArraySpliceWrites.lexAll ArraySpliceWrites.parse strict (script strict raw)
      (SpliceWrites.Seen false) :=
  fun strict _ _ _ sys s =>
    (SpliceWrites.file (sys := sys) (s := s)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
