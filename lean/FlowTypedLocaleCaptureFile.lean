import FlowTypedLocaleCaptureStore

/-! Compare every captured visitor image with an independently
initialized copy. The local receiver log is quantified over both
binding modes, regardless of the outer script mode. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleCaptureComposition
open TypedLocaleCapture
open Objects (Heap Object)
open Objects.TypedArrays (Element)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Factory)
open Flow.Linear (Code machine effect)
open Flow.Effect (Implements)
open DataViewFlow (Trace)
open GeneratorMeta (V)
variable {p : TypedLocaleCapture.Program} {e : Element} {f : Factory} {a b : Snapshot}
  {x y : V} {strict : Bool} {h t : Memory}
open TypedCtorNewComposition (expect expect_iff)
open TypedFill (Initialized initialized_iff)
open TypedLocaleTagComposition (Output output_iff)
open TypedLocaleComposition (Sheet sheet_iff)

def Equal (a b : Snapshot) :=
  Trace (expect (a.record.length = b.record.length)) () () () ∧
    ∀ i, i < a.record.length.getD 0 → Trace (expect (a.value i = b.value i)) () () ()

theorem equal_iff : Equal a b ↔ Compared a b :=
  and_congr expect_iff (forall_congr' fun _ => forall_congr' fun _ => expect_iff)

def Observed (p : TypedLocaleCapture.Program) (t : TypedLocale.Memory) :=
  ∃ x y, p.input.cells = [x,y] ∧ t.extra.seen = [.primitive x,.primitive y] ∧
    ∀ strict, Captured strict (.primitive x) (.primitive y) ∧
      Stored (kept strict 0 (.primitive x)) (kept strict 1 (.primitive y))

theorem observed_iff {t : TypedLocale.Memory} : Observed p t ↔ Saved p t :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun _ => pair_iff))

def Checked (p : TypedLocaleCapture.Program) :=
  p.site = .direct ∧ Sheet p.input fun e _ le s =>
    ∃ t other, Output p s t ∧ Observed p t ∧
      Initialized (secondary p.input) e .passthrough le other ∧
      Equal s ((secondary p.input).snapshot e .passthrough le other)

theorem checked_iff : Checked p ↔ Passed p := by
  apply and_congr Iff.rfl
  apply sheet_iff
  intro e f
  constructor
  · rintro ⟨get,all⟩
    refine ⟨get,fun le => ?_⟩
    obtain ⟨mem,ready,t,other,returned,saved,copy,equal⟩ := all le
    exact ⟨mem,t,other,ready,output_iff.mp returned,observed_iff.mp saved,
      initialized_iff.mp copy,equal_iff.mp equal⟩
  · intro ok
    refine ⟨ok.method,fun le => ?_⟩
    obtain ⟨mem,t,other,ready,returned,saved,copy,equal⟩ := ok.execution le
    exact ⟨mem,ready,t,other,output_iff.mpr returned,observed_iff.mpr saved,
      initialized_iff.mpr copy,equal_iff.mpr equal⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedLocaleCapture.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedLocaleCapture.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedLocaleCaptureComposition
