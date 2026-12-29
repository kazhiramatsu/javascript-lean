namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArraySparseProxy.Staged.Certificate body :=
  arraySparseProxySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem diagnostic : ∀ strict, ArraySparseProxy.Staged.Pass strict (script strict raw) :=
  ArraySparseProxy.Staged.passBoth proposal bind comment

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
