namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedMixedSet.Staged.Certificate body :=
  typedMixedSetSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem proved : ∀ strict, TypedMixedSet.Staged.Pass strict (script strict raw) :=
  TypedMixedSet.Staged.passBoth proposal bind comment

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Files.groupedSource JsProof.Flow.Linear.machine w TypedMixedSet.readPiece TypedMixedSet.grouped
      strict (script strict raw) TypedMixFile.Evidence :=
  fun strict _ w => (TypedMixFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
