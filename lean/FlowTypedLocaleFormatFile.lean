import FlowTypedLocaleFormatNative
import FlowTypedInternalLength

/-! Compare the format reference expression on the same inputs as the
scan, or install the shadow getter with the direct factory and verify
the scan count and the independent counter trace. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleFormatComposition
open TypedLocaleFormat
open TypedLocaleFormat.Literal
open Objects (Heap)
open Objects.TypedArrays (Element)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Factory Features)
open Flow.Linear (Code machine)
open Flow.Effect (Implements)
open DataViewFlow (Trace)
open GeneratorMeta (V)
open Values (Text Datum)
variable {p : TypedLocaleFormat.Program} {e : Element} {f : Factory} {s : Snapshot}
  {v : V} {sep : Text} {args : List V}
open TypedLocaleComposition (Source SiteChecks Sheet sheet_iff site_iff)
open TypedInternalComposition (counter counter_iff Hooks hooks_iff)
open Flow.LocaleSchedule (typed adapt adapted scan scan_iff)
open Objects.ArrayJoin (render)
open TypedArrayVisits (visit_iff)
open TypedArrayFamily (visits_iff)

def Observe (p : TypedLocaleFormat.Program) (s : Snapshot) :=
  ∀ format sep, Sized p.input.cells format sep → ∀ args,
    let m := methods s format
    let n := p.input.cells.length
    let value := render sep 0 [] (p.input.cells.map format)
    Trace (typed m s.record sep args) initial (.normal value,n) initial ∧
    match p.getter with
    | none => Triple s format sep value
    | some calls => calls = 0 ∧
        Trace (scan (adapt m args) ⟨s.record.id,n,sep⟩ 0 [] n) initial (.normal value,n) initial ∧
        ∀ start, Trace (counter 0 n) start () start

theorem observe_iff : Observe p s ↔ Observed p s := by
  refine forall_congr' fun format => forall_congr' fun sep => forall_congr' fun _ =>
    forall_congr' fun args => ?_
  dsimp only
  have ok := models s format
  refine and_congr (Flow.LocaleSchedule.trace ok) ?_
  cases p.getter with
  | none => exact triple_iff
  | some n => exact and_congr Iff.rfl (and_congr
      (Flow.VM.execution_iff.trans (scan_iff (adapted ok args))) (forall_congr' fun _ => counter_iff))

def verifyResult (p : TypedLocaleFormat.Program) : TypedLocaleComposition.Check :=
  fun _ _ _ s => Observe p s

theorem visit_iff_source :
    Source p.input (verifyResult p) e f ↔ Visit p e f := by
  constructor
  · rintro ⟨get,all⟩
    refine ⟨get,fun le => ?_⟩
    obtain ⟨mem,ready,ran⟩ := all le
    exact ⟨mem,ready,observe_iff.mp ran⟩
  · intro ok
    refine ⟨ok.selected,fun le => ?_⟩
    obtain ⟨mem,ready,ran⟩ := ok.execution le
    exact ⟨mem,ready,observe_iff.mpr ran⟩

def Checked (p : TypedLocaleFormat.Program) :=
  match p.getter with
  | none => Sheet p.input (verifyResult p)
  | some n => n = 0 ∧ (∀ flags : Features, flags.direct = [Factory.passthrough]) ∧
      ∀ half, let es := p.input.family.elements half
        Trace (TypedArrayVisits.visit (fun e => TypedLocaleComposition.lookup e .passthrough) es)
          () es () ∧
        ∀ e ∈ es, Hooks e TypedLocale.methodKey ∧
          SiteChecks p.input (verifyResult p) e .passthrough

theorem checked_iff : Checked p ↔ Passed p := by
  rw [Checked,Passed]
  cases p.getter with
  | none => exact sheet_iff fun _ _ => visit_iff_source
  | some n =>
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun half => ?_))
    rw [visits_iff]
    constructor
    · rintro ⟨methods,all⟩ e member
      obtain ⟨hooks,ran⟩ := all e member
      exact ⟨hooks_iff.mp hooks,visit_iff_source.mp
        (site_iff.mp ⟨(visit_iff.mp methods).2 e member,ran⟩)⟩
    · intro all
      refine ⟨visit_iff.mpr ⟨rfl,fun e hit => ?_⟩,fun e hit => ?_⟩
      · exact (site_iff.mpr (visit_iff_source.mpr (all e hit).2)).1
      · exact ⟨hooks_iff.mpr (all e hit).1,
          (site_iff.mpr (visit_iff_source.mpr (all e hit).2)).2⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedLocaleFormat.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedLocaleFormat.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedLocaleFormatComposition
