import FlowResizeSetTargetCode

/-! Lift every checked command to both stores. The command VM and
the physical actions agree at every cut, including after overflow
or target validation failures. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSetTarget
open Flow.Linear (Code machine)
open Flow (Runs)
open DataViewFlow (Trace)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.DataViews (zeros)
open IteratorResize (Region extent)
open IteratorResizeEdit (cell pack unpackCells)
open IteratorRegrow (Views)
open TypedRABSetTarget (Packet Command Argument Expected full)
open TypedRABSetSource (toIndex)
open TypedResizeComposition (snapshot snapshot_iff)
variable {e : Element} {r : Region} {le : Bool} {b t : Block} {xs ys p q : Packet}
  {x : Option Nat} {arg : Argument} {exit : Expected} {table : Views}
  {op : Command} {ops : List Command}
open TypedRABSetTarget (check)

def machineFor (table : Views) (e : Element) (le : Bool) :
    Flow.Linear.Paired.Program Packet Block Command where
  valid := Scene e le
  step p b op q t := Act table e le p b op t ∧ TypedRABSetTarget.step table p op = some q
  code := command table
  projects _ edge := command_iff.mpr edge.2

def Checked (table : Views) (e : Element) (le : Bool) :=
  Flow.Linear.Paired.Path (machineFor table e le)

theorem checked_trace (path : Checked table e le p b ops q t) :
    Trace (Flow.Series.compile (command table) ops) p () q :=
  Flow.Linear.Paired.trace path

theorem checked_append {more : List Command} :
    Checked table e le p b (ops ++ more) q t ↔
    ∃ mid store, Checked table e le p b ops mid store ∧
      Checked table e le mid store more q t :=
  Flow.Linear.Paired.append

theorem checked_path (path : Checked table e le p b ops q t) : Path table e le p b ops := by
  induction ops generalizing p b with
  | nil => exact path.1
  | cons op rest ih =>
    obtain ⟨_,_,_,one,tail⟩ := path
    exact ⟨_,_,one.1,ih tail⟩

theorem checked_iff (before : Scene e le p b) :
    (∃ q t, Checked table e le p b ops q t) ↔ check table p ops = true := by
  induction ops generalizing p b with
  | nil => exact ⟨fun _ => rfl,fun _ => ⟨_,_,before,rfl,rfl⟩⟩
  | cons op rest ih =>
    rw [check]
    constructor
    · rintro ⟨_,_,_,mid,u,one,tail⟩
      have scene : Scene e le mid u := by cases rest <;> exact tail.1
      have calcRow : TypedRABSetTarget.step table p op = some mid := one.2
      rw [calcRow]
      exact (ih scene).mp ⟨_,_,tail⟩
    · intro ran
      cases row : TypedRABSetTarget.step table p op with
      | none => rw [row] at ran;cases ran
      | some mid =>
        rw [row] at ran
        obtain ⟨u,edge,img⟩ := TypedRABSetTarget.act (snapshot_iff.mp before) row
        obtain ⟨q,t,path⟩ := (ih (snapshot_iff.mpr img)).mpr ran
        exact ⟨q,t,before,mid,u,⟨act_iff.mpr edge,row⟩,path⟩

theorem synchronized_iff (before : Scene e le p b) :
    (∃ t, Checked table e le p b ops q t) ↔ Trace (Flow.Series.compile (command table) ops) p () q := by
  refine ⟨fun ⟨_,ok⟩ => checked_trace ok,?_⟩
  rw [Trace,Flow.VM.execution_iff]
  induction ops generalizing p b with
  | nil =>
    intro ran
    exact ⟨b,before,Flow.Series.empty.mp ran,rfl⟩
  | cons op rest ih =>
    intro ran
    obtain ⟨mid,first,tail⟩ := Flow.Series.cons.mp ran
    have row := command_iff.mp first
    obtain ⟨u,edge,img⟩ := TypedRABSetTarget.act (snapshot_iff.mp before) row
    obtain ⟨t,path⟩ := ih (snapshot_iff.mpr img) tail
    exact ⟨t,before,mid,u,⟨act_iff.mpr edge,row⟩,path⟩

end JsProof.Test262.ResizeSetTarget
