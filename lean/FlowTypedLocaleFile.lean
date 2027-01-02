import FlowTypedLocaleSheet

/-! Empty inputs must succeed even when every callback would block.
Failing inputs preserve the exact prefix, site, count and thrown object. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleComposition
open TypedLocale
open TypedSpecies (Input)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Factory Features)
open Flow.Linear (Code machine effect)
open DataViewFlow (Trace)
open GeneratorMeta (V str)
open Values (Text)
variable {p : TypedLocale.Program} {a : Input} {e : Element} {f : Factory} {le : Bool}
  {mem : Bytes} {s : Snapshot} {h t : Memory} {x : Hook}
open TypedCtorNewComposition (expect expect_iff)
open Flow.LocaleSchedule (typed Methods)

def NoCalls (s : Snapshot) :=
  ∀ S (m : Methods S Empty Empty) h sep args,
    Trace (typed m s.record sep args) h (.normal [],0) h

theorem no_calls : NoCalls s ↔ s.record.length = some 0 := by
  let test : Hook := ⟨.numeric,.direct,.tag⟩
  exact ⟨fun ok => Flow.LocaleSchedule.unused _ |>.mp
    (ok _ (schedule test s) (initial test) [] []),
    fun size _ m _ _ _ => (Flow.LocaleSchedule.unused m).mpr size⟩

def Observe (a : Input) (s : Snapshot) : Option Fault → Prop
  | none => a.cells = [] ∧ NoCalls s
  | some fault =>
    fault.expected = (if fault.later then 2 else 1) ∧
    ∃ id t, Trace (expect (Caught fault a.cells id t)) () () () ∧
      ∀ sep, Room sep → ∀ args,
        Trace (run (fault.hook a) s sep args) (initial (fault.hook a))
          (.throwValue (.object id),fault.expected) t

theorem observe_iff {failure : Option Fault} :
    Observe a s failure ↔ Observed a s failure := by
  cases failure with
  | none =>
    rw [Observe,no_calls,Observed]
    let test : Hook := ⟨.numeric,.direct,.tag⟩
    exact ⟨fun ⟨empty,size⟩ => ⟨empty,fun _ _ _ _ _ => Objects.TypedArrays.Locale.empty size⟩,
      fun ⟨empty,ok⟩ => ⟨empty,(ok _ (ops test s) (initial test) [] []).complete⟩⟩
  | some fault =>
    constructor
    · rintro ⟨work,id,t,seen,all⟩
      exact ⟨work,id,t,expect_iff.mp seen,fun sep live args => run_iff.mp (all sep live args)⟩
    · rintro ⟨work,id,t,seen,all⟩
      exact ⟨work,id,t,expect_iff.mpr seen,fun sep live args => run_iff.mpr (all sep live args)⟩

def Checked (p : TypedLocale.Program) :=
  Sheet p.input fun _ _ _ s => Observe p.input s p.failure

theorem checked_iff : Checked p ↔ Passed p := by
  apply sheet_iff
  intro e f
  constructor
  · rintro ⟨access,all⟩
    refine ⟨access,fun le => ?_⟩
    obtain ⟨mem,ready,run⟩ := all le
    exact ⟨mem,ready,observe_iff.mp run⟩
  · intro ok
    refine ⟨ok.lookup,fun le => ?_⟩
    obtain ⟨mem,ready,run⟩ := ok.run le
    exact ⟨mem,ready,observe_iff.mpr run⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedLocale.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedLocale.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedLocaleComposition
