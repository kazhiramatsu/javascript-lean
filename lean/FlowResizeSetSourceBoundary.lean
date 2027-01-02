import FlowResizeSetSourceChecked

/-! Two caught calls on an invalidated fixed view. The bare action
relation lets the intermediate row disappear and then reappear, even
with sound endpoints. No bytes change. The certificate path excludes
that intermediate row and still runs the same two source commands. -/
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
def sampleKind : Element := .bigInt64
def sampleRegion : Region := ⟨0,some 1⟩
def sampleViews : Views := ⟨sampleRegion,sampleRegion,sampleRegion,sampleRegion⟩
def sampleCall : Command := .transfer .fixed none true
def samplePacket (row : Row) : Packet := ⟨[],row⟩
def sampleMem : Memory := (extent sampleKind 0 zeros,zeros)

theorem sampleReady : Scene true sampleKind sampleKind true (samplePacket initial) sampleMem.1 sampleMem.2 :=
  ⟨IteratorResizeEdit.transfer
    (IteratorStable.empty_image (n:=0) sampleKind true (Nat.zero_le _)),
    target_iff.mpr (TypedRABSetSource.start true sampleKind true)⟩

theorem sampleCallBetween (xs ys : Row) :
    TypedRABSetSource.Act sampleViews true sampleKind sampleKind true (samplePacket xs) sampleMem.1 sampleMem.2
      sampleCall (samplePacket ys) sampleMem.1 sampleMem.2 :=
  .call (.iteratorError rfl rfl)

theorem sampleSpurious :
    TypedRABSetSource.Steps sampleViews true sampleKind sampleKind true (samplePacket initial) sampleMem.1 sampleMem.2 [sampleCall,sampleCall] ∧
    TypedRABSetSource.Act sampleViews true sampleKind sampleKind true (samplePacket initial) sampleMem.1 sampleMem.2
      sampleCall (samplePacket []) sampleMem.1 sampleMem.2 ∧
    ¬ Checked sampleViews true sampleKind sampleKind true (samplePacket initial) sampleMem [sampleCall] (samplePacket []) sampleMem :=
  ⟨.more (sampleCallBetween initial []) (.more (sampleCallBetween [] initial) (.done (scene_iff.mp sampleReady))),
    sampleCallBetween initial [],fun h => by cases (failed_call h).2.1⟩

theorem sampleRetained :
    ∃ q n, Checked sampleViews true sampleKind sampleKind true (samplePacket initial) sampleMem [sampleCall,sampleCall] q n ∧
      q.target = initial ∧ n = sampleMem := by
  obtain ⟨q,n,path⟩ := (checked_iff (table:=sampleViews) (ops:=[sampleCall,sampleCall]) sampleReady rfl).mpr rfl
  obtain ⟨mid,u,one,two⟩ := (checked_append (ops:=[sampleCall]) (more:=[sampleCall])).mp path
  have first := failed_call one
  have second := failed_call two
  exact ⟨q,n,path,(first.2.1.trans second.2.1).symm,(first.2.2.trans second.2.2).symm⟩

end JsProof.Test262.ResizeSetSource
