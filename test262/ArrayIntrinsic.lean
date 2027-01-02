namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArrayIntrinsic.Staged.Certificate body :=
  arrayIntrinsicSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem proved : ∀ strict, ArrayIntrinsic.Staged.Pass strict (script strict raw) :=
  ArrayIntrinsic.Staged.passBoth proposal bind comment

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Files.groupedSource JsProof.Flow.Linear.machine w ArrayIntrinsic.readPiece ArrayIntrinsic.grouped
      strict (script strict raw) ArrayIntrinsicVM.Checked :=
  fun strict _ w =>
    (ArrayIntrinsicVM.file (sys := JsProof.Flow.Linear.machine) (s := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
