namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def exactMode : AsyncIteratorThis.Certificate body true :=
  asyncIteratorThisSnapshot% 1 "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem proved : AsyncIteratorThis.Pass true (script true raw) :=
  AsyncIteratorThis.pass exactMode bind comment

theorem composed : AsyncIteratorThisComposition.Pass true (script true raw) :=
  AsyncIteratorThisComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
