import Test262TypedSpeciesResizeRead

/-!
Construct the destination as a tracking view on a separate block.
The resize and ordinary descriptor updates have disjoint state.
Preserve their source order and validate the same view after shrinking.
The type error is caused by the positive minimum, not the view brand.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedArrays.Species (Arguments Produced)
open TypedArrayStates (Layout)
open TypedArrayFamily (Family)
open TypedCallback (Parts compatible)
open TypedCallback.Read (nat create)
open SpeciesConstructor (ctorKey Selected)
open TypedArrays (Witness)
open TypedSpecies (Input Memory Edit Site Failure Changed Began Complete request kept
  sourceBuffer outputBuffer resultId original selection initial)
open TypedSpecies.Read (ctor box species define input literal endAll endPass)
open TypedArrays.Species (Sufficient)
open TypedSpecies (customId symbol)
open TypedArraySetup (tracks)
open TypedArrays.Species (number)
open TypedSpecies (Op projected ops returned)
open Resizable (Block Resize)
open TypedArrays (View)

def Program.block (p : Program) (mem : DataViews.Bytes) : Block :=
  ⟨p.bytes,p.limit,fun i j => if i = outputBuffer then 0 else mem i j⟩

def start (k : Element) : View := ⟨k,outputBuffer,0,none⟩

def holder := (TypedSpecies.applyEdit initial (.write .own (.object 3))).getD initial
def stored := (TypedSpecies.applyEdit holder (.write .species (.object customId))).getD holder
def invoked := (returned stored .resized).2

inductive Event where
  | edit (change : Edit)
  | shrink

def Program.events (p : Program) : List Event :=
  let change := [Event.edit (.write .own (.object 3)),.edit (.write .species (.object customId))]
  if p.before then .shrink :: change else change ++ [.shrink]

inductive Trace : Memory → Block → List Event → Memory → Block → Prop where
  | nil : Trace h block [] h block
  | edit : Changed h x t → Trace t b xs u last → Trace h b (.edit x :: xs) u last
  | shrink : Resize outputBuffer b 0 true (true,t) → Trace h t xs u last →
      Trace h b (.shrink :: xs) u last

theorem trace (p : Program) (mem : DataViews.Bytes) :
    Trace initial (p.block mem) p.events stored (Resizable.resized outputBuffer (p.block mem) 0) := by
  have set : Changed initial (.write .own (.object 3)) holder := TypedSpecies.changed rfl
  have hook : Changed holder (.write .species (.object customId)) stored := TypedSpecies.changed rfl
  unfold Program.events
  cases p.before
  · exact .edit set (.edit hook (.shrink (.transferred (Nat.zero_le _)) .nil))
  · exact .shrink (.transferred (Nat.zero_le _)) (.edit set (.edit hook .nil))

structure PreparedResult (p : Program) (k : Element) (mem : DataViews.Bytes) : Prop where
  reserved : p.bytes ≤ p.limit
  installed : Resizable.create resultId (start k) (p.block mem) =
    some (Resizable.sample resultId (start k) (p.block mem))
  initialLength : (Resizable.sample resultId (start k) (p.block mem)).length = some (p.bytes/k.bytes)
  order : Trace initial (p.block mem) p.events stored (Resizable.resized outputBuffer (p.block mem) 0)
  preserved : ∀ j, (Resizable.resized outputBuffer (p.block mem) 0).data sourceBuffer j =
    mem sourceBuffer j
  shrunk : Resizable.sample resultId (start k) (Resizable.resized outputBuffer (p.block mem) 0) =
    projected k none
  valid : TypedArrays.validate (TypedSpecies.slots k invoked) (fun _ => .live 0) (.object resultId) =
    .normal (projected k none)
  length : (projected k none).length = some 0

theorem prepared {p : Program} (bound : p.bytes ≤ p.limit) (k : Element) (mem : DataViews.Bytes) :
    PreparedResult p k mem := by
  have full := Resizable.full resultId outputBuffer k (p.block mem)
  have shrink : Resize outputBuffer (p.block mem) 0 true
      (true,Resizable.resized outputBuffer (p.block mem) 0) := .transferred (Nat.zero_le _)
  refine ⟨bound,full.1,full.2,trace ..,?_,rfl,?_,?_⟩
  · intro j
    exact shrink.frame (show sourceBuffer ≠ outputBuffer by decide) j
  · have fit : (projected k none).view.Fits 0 :=
      (TypedArrays.tracking_iff rfl).mpr (Nat.zero_le _)
    exact TypedArrays.accepted_iff.mpr ⟨_,_,0,rfl,rfl,rfl,fit,rfl⟩
  · have empty := Resizable.tracks (id:=resultId) (v:=start k) shrink rfl (Nat.zero_le 0)
    exact empty.trans (congrArg some (Nat.zero_div _))

structure Rejected (p : Program) (k : Element) (le : Bool) (mem : DataViews.Bytes) : Prop where
  buffer : PreparedResult p k mem
  method : TypedSpecies.Inherited (p.source.sample.request.layout k .passthrough) p.method.action
  schedule : Began p.source k .passthrough le mem p.method.action (.size p.count)
  choice : Selected selection stored 0 (.normal customId,stored)
  construct : TypedSpecies.construct customId (.size p.count) stored =
    some (.normal (.object resultId),invoked)
  reason : TypedArrays.Species.check k (.size p.count) (projected k none) = .typeError
  thrown : Produced (ops k) (original p.source k .passthrough) (.size p.count) stored
    (.typeError,invoked)

theorem rejected {p : Program} {k : Element} {le mem}
    (ok : verify p = true) (ready : Prepared p.source.sample k .passthrough le mem) :
    Rejected p k le mem := by
  obtain ⟨valid,startEq⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨good,bounds⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨small,pos⟩ := of_decide_eq_true bounds
  have out := prepared small k mem
  have selected : Selected selection stored 0 (.normal customId,stored) :=
    SpeciesConstructor.run_iff.mp rfl
  have make : TypedSpecies.construct customId (.size p.count) stored =
      some (.normal (.object resultId),invoked) := rfl
  refine ⟨out,TypedSpecies.lookup _ _,TypedSpecies.began good ready (of_decide_eq_true startEq),
    selected,make,TypedSpecies.short_result _ _ _ pos out.length,?_⟩
  have short : TypedSpecies.insufficient (.size p.count) invoked = true := decide_eq_true pos
  exact .normal selected (.normal make (Prod.ext (TypedSpecies.denied short k) rfl))
end JsProof.Test262.TypedSpeciesResize
