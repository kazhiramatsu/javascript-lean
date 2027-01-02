import FlowResizeWindowPath
import FlowResizeAtLogical

/-! Each constructor run has a VM trace for exactly the parsed actions.
The auxiliary input to each instruction is the prior transition's
actual final block. The trace and final image use the same endpoint. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.ResizeWindow
open IteratorStable (empty)
open IteratorResize (extent)
open TypedRABWindow (Script blank Performs)
open Objects.TypedArrays (Element)
open Objects.DataViews (zeros)
open TypedResizeComposition (snapshot)
open Flow.Linear
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {p : Script}

def Performed (p : Script) (le : Bool) (e : Element) :=
  let w : World := (blank,empty p.setup.initial)
  let b := extent e p.setup.initial zeros
  let vm := Inputs.annotated (model p.setup.views e le)
  ResizeAt.Helpers e ∧ ∃ u d inputs, inputs.map Prod.snd = p.actions ∧
    Paired.Path vm w b inputs u d ∧
    Trace (Flow.Series.compile vm.code inputs) w () u ∧ Trace (snapshot e le u.2 d) () () ()

theorem performed_iff : Performed p le e ↔ Performs p le e := by
  constructor
  · rintro ⟨helper,u,d,inputs,eq,path,_,final⟩
    exact ⟨ResizeAt.helpers_iff.mp helper,steps_iff.mp ⟨u,d,⟨inputs,eq,path⟩,final⟩⟩
  · rintro ⟨helper,steps⟩
    obtain ⟨u,d,path,final⟩ := steps_iff.mpr steps
    obtain ⟨inputs,eq,edges,trace⟩ := Inputs.replay path
    exact ⟨ResizeAt.helpers_iff.mpr helper,u,d,inputs,eq,edges,trace,final⟩

def Passed (p : Script) :=
  p.setup.Ready ∧ p.declarations = [] ∧
  ∀ le enabled, TypedArrayFamily.Visits (Performed p le) (ForOf.Resize.constructors enabled)

theorem passed_iff : Passed p ↔ TypedRABWindow.Passed p := by
  constructor
  · rintro ⟨setup,none,run⟩
    exact ⟨setup,none,fun le enabled => TypedArrayFamily.visits_iff.mpr
      fun e m => performed_iff.mp (TypedArrayFamily.visits_iff.mp (run le enabled) e m)⟩
  · intro ok
    exact ⟨ok.setup,ok.only,fun le enabled => TypedArrayFamily.visits_iff.mpr
      fun e m => performed_iff.mpr (TypedArrayFamily.visits_iff.mp (ok.loop le enabled) e m)⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ IteratorFragments.Spells TypedRABWindow.read true items source ∧
    TypedRABWindow.grouped items = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABWindow.Staged.Pass strict effective :=
  ⟨fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mp ok⟩,
    fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mpr ok⟩⟩

theorem passBoth {src pre source : String} (cert : TypedRABWindow.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedRABWindow.Staged.passBoth cert bind comment strict)

end JsProof.Test262.ResizeWindow
