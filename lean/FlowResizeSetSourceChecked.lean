import FlowResizeSetSourceCode

/-! Lock the physical and logical stores together at every command
boundary. This strengthens bare Steps. It holds for the staged
certificates because those check the computed successor row too. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSetSource
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Species (big)
open Objects.Resizable (Block)
open Objects.DataViews (Bytes zeros)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResizeEdit (cell pack unpackCells)
open TypedRABSetSource (Row entries dst initial buffer combine offset toIndex)
open ByteConversions (Column)
open Flow.Linear (Code machine fetch fetch_runs require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e d : Element} {fixed le : Bool} {r : Region} {s : Buffer} {b u : Block}
  {h t : Bytes} {a w : Witness} {i : Nat} {x : Option Nat} {xs ys : Row} {vs : Column}
open TypedRABSetSource (Packet Command)
open IteratorRegrow (Views)
variable {table : Views} {p q : Packet} {op : Command} {ops : List Command}
open TypedRABSetSource (check)
abbrev Memory := Block × Bytes

def machineFor (table : Views) (fixed : Bool) (e d : Element) (le : Bool) :
    Flow.Linear.Paired.Program Packet Memory Command where
  valid p mem := Scene fixed e d le p mem.1 mem.2
  step p prev op q mem := Act table fixed e d le p prev.1 prev.2 op q mem.1 mem.2 ∧
    TypedRABSetSource.step table p op = some q
  code := command table e
  projects valid edge := command_ok valid edge.1 edge.2

def Checked (table : Views) (fixed : Bool) (e d : Element) (le : Bool) :=
  Flow.Linear.Paired.Path (machineFor table fixed e d le)

variable {m n : Memory}

theorem checked_trace (valid : Checked table fixed e d le p m ops q n) :
    Trace (Flow.Series.compile (command table e) ops) p () q :=
  Flow.Linear.Paired.trace valid

theorem checked_append {more : List Command} :
    Checked table fixed e d le p m (ops ++ more) q n ↔
    ∃ mid store, Checked table fixed e d le p m ops mid store ∧
      Checked table fixed e d le mid store more q n :=
  Flow.Linear.Paired.append

theorem checked_path (valid : Checked table fixed e d le p m ops q n) :
    Path table fixed e d le p m.1 m.2 ops := by
  induction ops generalizing p m with
  | nil => exact valid.1
  | cons op rest ih =>
    obtain ⟨_,_,_,one,tail⟩ := valid
    exact ⟨_,_,_,one.1,ih tail⟩

theorem checked_iff (before : Scene fixed e d le p b h) (family : big e = big d) :
    (∃ q n, Checked table fixed e d le p (b,h) ops q n) ↔ check table p ops = true := by
  induction ops generalizing p b h with
  | nil => exact ⟨fun _ => rfl,fun _ => ⟨_,_,before,rfl,rfl⟩⟩
  | cons op rest ih =>
    rw [check]
    constructor
    · rintro ⟨q,n,_,mid,⟨u,t⟩,one,tail⟩
      have scene : Scene fixed e d le mid u t := by
        cases rest <;> exact tail.1
      have result : TypedRABSetSource.step table p op = some mid := one.2
      rw [result]
      exact (ih scene).mp ⟨_,_,tail⟩
    · intro ran
      cases result : TypedRABSetSource.step table p op with
      | none => rw [result] at ran;cases ran
      | some mid =>
        rw [result] at ran
        obtain ⟨u,t,edge,scene⟩ := TypedRABSetSource.act (scene_iff.mp before) family result
        obtain ⟨q,n,path⟩ := (ih (scene_iff.mpr scene)).mpr ran
        exact ⟨q,n,before,mid,(u,t),⟨act_iff.mpr edge,result⟩,path⟩

theorem failed_call {name : IteratorResize.Name}
    (one : Checked table fixed e d le p m [.transfer name x true] q n) :
    p.source = q.source ∧ p.target = q.target ∧ m = n := by
  obtain ⟨_,_,_,⟨edge,computed⟩,_,rfl,rfl⟩ := one
  change TypedRABSetSource.step table p (.transfer name x true) = _ at computed
  obtain ⟨ys,read,last⟩ := Objects.Assign.map_some computed
  unfold TypedRABSetSource.move at read
  split at read
  · split at read
    · cases read
      cases last
      exact ⟨rfl,rfl,Prod.ext edge.2.2.symm (caught edge.1).symm⟩
    · cases read
  · cases read

end JsProof.Test262.ResizeSetSource
