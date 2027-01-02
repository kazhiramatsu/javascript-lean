namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IteratorArrayMeta.Tokens × IteratorArrayMeta.Program :=
  iteratorArrayCtorSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorArrayMeta.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorArrayMeta.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.both = true := by kernel_rfl
theorem proved : ∀ strict, IteratorArrayMeta.Pass false strict (script strict raw) :=
  IteratorArrayMeta.passBoth (helpers := false) bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W) (now : JsProof.Values.Number) (n : Nat),
    Accepted JsProof.Flow.Linear.machine w IteratorArrayMeta.lexAll IteratorArrayMeta.parse strict (script strict raw)
      (ArrayIteratorClient.Tested false now n) :=
  fun strict _ w now n =>
    (ArrayIteratorClient.file (sys := JsProof.Flow.Linear.machine) (w := w) (now := now) (n := n)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
