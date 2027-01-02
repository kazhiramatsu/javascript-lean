namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArraySortResize.Staged.Certificate body :=
  arraySortResizeSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem proved : ∀ strict, ArraySortResize.Staged.Pass strict (script strict raw) :=
  ArraySortResize.Staged.passBoth proposal bind comment

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W Q R : Type) (sys : JsProof.Flow.System W Q R) (s : W),
    Files.groupedSource sys s ArraySortResize.readPiece ArraySortResize.grouped strict (script strict raw)
      SortViews.Checked :=
  fun strict _ _ _ sys s =>
    (SortViews.file (sys := sys) (s := s)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
