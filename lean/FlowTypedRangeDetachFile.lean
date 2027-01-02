import FlowTypedRangeDetachHook

/-! After the hook, a length check uses the original typed slots
even when the prototype now points to an ordinary array. No normal
plan with the same starting state can reach a write phase. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeDetachComposition
open TypedRangeDetach
open Objects (Heap)
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Ranges (Ops Request)
open TypedArrayFamily (Family Factory Features)
open TypedSetGate (isBig)
open Flow.Linear (Code effect sequence fetch require)
open Flow.TypedRanges (Port Models Command prepare prepare_iff)
open GeneratorMeta (V str)
open Values (Datum)
open DataViewFlow (Trace)
open TypedRangeComposition (step step_iff select Found found_iff Across across_iff)
open GeneratorMeta (num)
open TypedArrayStates (Layout)
open TypedArraySetup (factories)
open TypedCtorNewComposition (expect expect_iff)
variable {p : TypedRangeDetach.Program} {e : Element} {f : Factory} {n v : Nat}
  {h t : Memory} {out : Objects.Completion Command} {q : Request}
open TypedRangeComposition (port)
open Flow.PrototypeGraph (set)

theorem method_iff {l : Layout} {cap : Capacity} :
    (Trace (select q l.kind) () () () ∧ Found q l cap) ↔ Selected q l cap := by
  cases q <;> exact found_iff

def Scenario (p : TypedRangeDetach.Program) (e : Element) (f : Factory) :=
  Configured p.count e f ∧ Found p.request (layout p.count e f) (.live (room p.count e)) ∧
    Started p e f ∧ Represents p e f

theorem visit_iff : (Trace (select p.request e) () () () ∧ Scenario p e f) ↔ Visit p e f := by
  constructor
  · rintro ⟨got,init,link,built,slots⟩
    exact ⟨configured_iff.mp init,method_iff.mp ⟨got,link⟩,started_iff.mp built,slots⟩
  · intro a
    obtain ⟨got,link⟩ := method_iff.mpr a.selected
    exact ⟨got,configured_iff.mpr a.source,link,started_iff.mpr a.filled,a.matchesSlots⟩

def Invalid (p : TypedRangeDetach.Program) :=
  let t := result p.hook
  Trace (port (available p) (fire p.hook) callable false).check t none t

theorem invalid_iff : Invalid p ↔ (machine p).check (result p.hook) = none := by
  rw [Invalid,Trace,Flow.Linear.trace_iff]
  change some ((machine p).check (result p.hook),result p.hook) = _ ↔ _
  exact ⟨fun eq => (Prod.mk.inj (Option.some.inj eq)).1,fun eq => by rw [eq]⟩

def Checked (p : TypedRangeDetach.Program) :=
  (∀ n, p.init = .dense n → Dense p.count n) ∧
  Across .numeric (factories .mutable) (fun e _ => select p.request e) (Scenario p) ∧
  Trace (issue p) start .typeError (result p.hook) ∧ Invalid p ∧
  (p.hook.change = true →
    Trace (set typed (some array)) (detached start) (.normal true) (result p.hook))

theorem checked_iff : Checked p ↔ Passed p := by
  rw [Checked,across_iff (goal:=Visit p) (fun _ _ => visit_iff),issue_iff,invalid_iff]
  constructor
  · rintro ⟨dense,all,raised,invalid,changes⟩
    exact ⟨fun n eq => dense_iff.mp (dense n eq),all,raised,invalid,
      fun eq => modified (changes eq),no_plan raised⟩
  · intro ok
    exact ⟨fun n eq => dense_iff.mpr (ok.dense n eq),ok.all,ok.throws,ok.invalid,preserved⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRangeDetach.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedRangeDetach.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedRangeDetachComposition
