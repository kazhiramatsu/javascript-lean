import FlowTypedDefineSeriesStep

/-! The sequence is compositional at the same heap and logical cells.
Erasing the per-write obligations leaves a single VM run of the
compiled commands, image checks included. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedDefineSeriesComposition
open TypedViewPlan TypedViewComposition TypedDefineSeries
open IteratorResize (Buffer Region Image)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Objects.Assign (indexKey)
open Flow.Linear (Code machine isolate isolate_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedSetStoreComposition (assertResult assert_iff)
variable {e : Element} {le : Bool} {b c : Block} {i v n : Nat} {s t : Buffer}
  {ctx : Context} {p : TypedDefineSeries.Program} {x : Slot} {r : Region}
open Objects.Properties (Hooks)
variable {hooks : Hooks Unit} {op : Command} {xs ys : List Command} {w u : State}

inductive Trail (ctx : Context) (e : Element) (le : Bool) (hooks : Hooks Unit) :
    State → List Command → State → Prop where
  | done {w : State} : Image e le w.1 w.2 → Trail ctx e le hooks w [] w
  | more {w t u : State} {op : Command} {xs : List Command} :
    Image e le w.1 w.2 →
    Trace (action ctx e le hooks op) w () t →
    Uniform ctx e le w.2 t.2 op →
    Trail ctx e le hooks t xs u →
    Trail ctx e le hooks w (op::xs) u

theorem start (tr : Trail ctx e le hooks w xs u) : Image e le w.1 w.2 := by
  cases tr <;> assumption

theorem path (tr : Trail ctx e le hooks w xs u) :
    Path e le (action ctx e le hooks) w xs u := by
  induction tr with
  | done img => exact path_iff.mpr ⟨.refl,img⟩
  | more img did _ _ ih =>
    obtain ⟨run,post⟩ := path_iff.mp ih
    exact path_iff.mpr ⟨Flow.VM.execution_iff.mpr (Flow.Series.cons.mpr
      ⟨_,Runs.bind_iff.mpr ⟨(),_,Flow.VM.execution_iff.mp (image_iff.mpr ⟨img,rfl⟩),
        Flow.VM.execution_iff.mp did⟩,Flow.VM.execution_iff.mp run⟩),post⟩

theorem split : Trail ctx e le hooks w (xs ++ ys) u ↔
    ∃ z, Trail ctx e le hooks w xs z ∧ Trail ctx e le hooks z ys u := by
  induction xs generalizing w with
  | nil =>
    exact ⟨fun run => ⟨w,.done (start run),run⟩,fun ⟨_,l,r⟩ => by cases l; exact r⟩
  | cons op xs ih =>
    constructor
    · intro run
      cases run with
      | more img did cond rest =>
        obtain ⟨z,l,r⟩ := ih.mp rest
        exact ⟨z,.more img did cond l,r⟩
    · rintro ⟨z,l,r⟩
      cases l with
      | more img did cond rest => exact .more img did cond (ih.mpr ⟨z,rest,r⟩)

def Executed (ctx : Context) (e : Element) (le : Bool) (hooks : Hooks Unit)
    (w : State) (xs : List Command) :=
  ∃ u, Path e le (action ctx e le hooks) w xs u ∧ Trail ctx e le hooks w xs u

theorem steps_iff : Executed ctx e le hooks (s,b) xs ↔ Steps ctx e le s b xs := by
  induction xs generalizing s b with
  | nil => exact ⟨fun ⟨_,_,run⟩ => .stop (start run),fun prev => by
      cases prev with
      | stop img => exact ⟨_,path (.done img),.done img⟩⟩
  | cons op xs ih =>
    constructor
    · rintro ⟨u,_,run⟩
      cases run with
      | @more _ z _ _ _ img did cond rest =>
        obtain ⟨t,c⟩ := z
        exact .more img ((step_iff img (start rest)).mp ⟨did,cond⟩) (ih.mp ⟨u,path rest,rest⟩)
    · intro prev
      cases prev with
      | more img step rest =>
        obtain ⟨u,_,tail⟩ := ih.mpr rest
        obtain ⟨did,cond⟩ := (step_iff (hooks:=hooks) img (start tail)).mpr step
        have run := Trail.more img did cond tail
        exact ⟨u,path run,run⟩

end JsProof.Test262.TypedDefineSeriesComposition
