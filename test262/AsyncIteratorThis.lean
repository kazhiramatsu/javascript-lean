namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def defaultMode : AsyncIteratorThis.Certificate body false :=
  asyncIteratorThisSnapshot% 0 "Case0.body"
def exactMode : AsyncIteratorThis.Certificate body true :=
  asyncIteratorThisSnapshot% 1 "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem proved : ∀ strict, AsyncIteratorThis.Pass strict (script strict raw) := by
  intro strict
  cases strict with
  | false => exact AsyncIteratorThis.pass defaultMode bind comment
  | true => exact AsyncIteratorThis.pass exactMode bind comment

theorem composed : ∀ strict, AsyncIteratorThisComposition.Pass strict (script strict raw) :=
  fun mode => AsyncIteratorThisComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
