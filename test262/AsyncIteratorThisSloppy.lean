namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def defaultMode : AsyncIteratorThis.Certificate body false :=
  asyncIteratorThisSnapshot% 0 "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem proved : AsyncIteratorThis.Pass false (script false raw) :=
  AsyncIteratorThis.pass defaultMode bind comment

theorem composed : AsyncIteratorThisComposition.Pass false (script false raw) :=
  AsyncIteratorThisComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
