import FlowTypedViewState
import FlowSeries

/-! Each command runs against the exact state left by its predecessor.
The trailing image check also covers an empty suffix. Concatenation
uses the same physical block at the boundary, including maximum size. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedViewComposition
open TypedViewPlan
open IteratorResize (Region Site Buffer)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {l : Layout} {b c : Block} {s : Buffer}
  {x : Slot} {r : Region} {i v n : Nat}
open Flow (Runs)
open Flow.Series (compile)
open IteratorResize (Image)
variable {C : Type} {act : C → Code State Unit} {xs ys : List C} {op : C} {u w : State}

def checked (e : Element) (le : Bool) (act : C → Code State Unit) (op : C) :=
  (image e le).bind fun _ => act op

def block (e : Element) (le : Bool) (act : C → Code State Unit) (xs : List C) :=
  (compile (checked e le act) xs).bind fun _ => image e le

def Path (e : Element) (le : Bool) (act : C → Code State Unit)
    (w : State) (xs : List C) (u : State) := Trace (block e le act xs) w () u

def Done (e : Element) (le : Bool) (act : C → Code State Unit)
    (w : State) (xs : List C) := ∃ u, Path e le act w xs u

theorem path_iff : Path e le act w xs u ↔
    Trace (compile (checked e le act) xs) w () u ∧ Image e le u.1 u.2 := by
  rw [Path,block,Trace,Flow.VM.execution_iff,Runs.bind_iff,Trace,Flow.VM.execution_iff]
  constructor
  · rintro ⟨⟨⟩,⟨t,c⟩,run,last⟩
    obtain ⟨ok,rfl⟩ := image_iff.mp (Flow.VM.execution_iff.mpr last)
    exact ⟨run,ok⟩
  · rintro ⟨run,ok⟩
    exact ⟨(),u,run,Flow.VM.execution_iff.mp (image_iff.mpr ⟨ok,rfl⟩)⟩

theorem start_image (done : Path e le act w xs u) : Image e le w.1 w.2 := by
  obtain ⟨run,post⟩ := path_iff.mp done
  cases xs with
  | nil => cases Flow.VM.execution_iff.mp run; exact post
  | cons op rest =>
    obtain ⟨_,firstStep,_⟩ := Flow.Series.cons.mp (Flow.VM.execution_iff.mp run)
    obtain ⟨⟨⟩,_,ok,_⟩ := Runs.bind_iff.mp firstStep
    exact (image_iff.mp (Flow.VM.execution_iff.mpr ok)).1

theorem append : Path e le act w (xs ++ ys) u ↔
    ∃ z, Path e le act w xs z ∧ Path e le act z ys u := by
  rw [path_iff,Trace,Flow.Series.trace_append]
  constructor
  · rintro ⟨⟨z,pre,post⟩,ok⟩
    have rest : Path e le act z ys u := path_iff.mpr ⟨post,ok⟩
    exact ⟨z,path_iff.mpr ⟨pre,start_image rest⟩,rest⟩
  · rintro ⟨z,pre,post⟩
    exact ⟨⟨z,(path_iff.mp pre).1,(path_iff.mp post).1⟩,(path_iff.mp post).2⟩

theorem stop : Done e le act (s,b) [] ↔ Image e le s b := by
  constructor
  · exact fun ⟨_,run⟩ => start_image run
  · exact fun ok => ⟨_,path_iff.mpr ⟨.refl,ok⟩⟩

theorem more : Done e le act (s,b) (op::xs) ↔ Image e le s b ∧
    ∃ t c, Trace (act op) (s,b) () (t,c) ∧ Done e le act (t,c) xs := by
  constructor
  · rintro ⟨u,done⟩
    obtain ⟨run,ok⟩ := path_iff.mp done
    obtain ⟨⟨t,c⟩,pre,tail⟩ := Flow.Series.cons.mp (Flow.VM.execution_iff.mp run)
    obtain ⟨⟨⟩,_,one,step⟩ := Runs.bind_iff.mp pre
    obtain ⟨good,rfl⟩ := image_iff.mp (Flow.VM.execution_iff.mpr one)
    exact ⟨good,t,c,Flow.VM.execution_iff.mpr step,u,path_iff.mpr
      ⟨Flow.VM.execution_iff.mpr tail,ok⟩⟩
  · rintro ⟨ok,t,c,step,u,done⟩
    obtain ⟨run,last⟩ := path_iff.mp done
    exact ⟨u,path_iff.mpr ⟨Flow.VM.execution_iff.mpr (Flow.Series.cons.mpr
      ⟨(t,c),Runs.bind_iff.mpr ⟨(),_,Flow.VM.execution_iff.mp (image_iff.mpr ⟨ok,rfl⟩),
        Flow.VM.execution_iff.mp step⟩,Flow.VM.execution_iff.mp run⟩),last⟩⟩

end JsProof.Test262.TypedViewComposition
