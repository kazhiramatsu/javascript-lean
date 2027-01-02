import FlowResizeBatchResult

/-! Run the method lookup and the argument expression before testing
the current bounds. On success, select the conversion schedule and
execute it on the original logical receiver. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeBatch
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorResizeEdit (Job Memory memory)
open TypedRABBatch (Update Motion)
open ForOf.Resize (scalar conversion)
open Flow.Linear (isolate isolate_iff require require_iff)
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open GeneratorMeta (V)
open Flow.Linear (Code effect machine)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le big : Bool} {r : Region} {j : Job}
  {s t u : Buffer} {b d z : Block} {h w : Memory}
  {n i x : Nat} {caught : Bool} {motion : Motion} {a : Update}
open TypedArrayFamily (projection address)
open TypedRABBatch (property entry)
open TypedCtorNewComposition (executeAt executeAt_iff)
open Objects (Calls)

def select (fn : Calls Unit) (e : Element) (j : Job) : Code Unit Unit :=
  let h := projection e .prototype (.named (property j))
  let key := TypedArrayProperties.propertyKey (.named (property j))
  executeAt (Flow.OrdinaryAccess.get (TypedIntrinsic.dispatch fn)
    (address .prototype e) key (.object owner) 2) h (.normal (.object (entry j).id)) h

def setup (fn : Calls Unit) (derived : Bool) (e : Element) (j : Job) : Code Unit Unit :=
  (select fn e j).bind fun _ => argument e derived j

theorem ready (fn : Calls Unit) (derived : Bool) (ok : Invoked r s e le b j caught t d) :
    Runs machine (setup fn derived e j) () () () :=
  Runs.bind_iff.mpr ⟨(),(),Flow.VM.execution_iff.mp (executeAt_iff.mpr (ok.lookup.2.2 fn)),
    evaluated derived ok.evaluated⟩

def proceed (r : Region) (e : Element) (j : Job) (caught : Bool) : Code Buffer Unit :=
  .read fun s => match r.length s.size with
    | none => require (caught = true) (.done ())
    | some n => require (caught = false)
        ((choose e n j).bind (execute r e n))

theorem proceeded (image : Image e le s b) (ok : Tried r s e le b j caught t d) :
    Runs machine (proceed r e j caught) s () t := by
  rw [proceed,Runs.read_iff]
  cases caught with
  | true =>
    have bad := ResizeAccess.enter_iff.mp ok.1
    cases dim : r.length s.size with
    | none => exact require_iff.mpr ⟨rfl,Runs.done_iff.mpr ⟨rfl,ok.2.1.symm⟩⟩
    | some n =>
      rw [(TypedRABBatch.validated image dim).1] at bad
      cases bad
  | false =>
    obtain ⟨_,n,m,len,plan,run⟩ := ok
    rw [← IteratorResize.measured image,len]
    exact require_iff.mpr ⟨rfl,Runs.bind_iff.mpr ⟨_,_,choose_run len plan,executes run⟩⟩

def invoke (fn : Calls Unit) (derived : Bool) (r : Region)
    (e : Element) (j : Job) (caught : Bool) : Code Buffer Unit :=
  (isolate () (setup fn derived e j)).bind fun _ => proceed r e j caught

theorem invoked (fn : Calls Unit) (derived : Bool) (image : Image e le s b)
    (ok : Invoked r s e le b j caught t d) :
    Runs machine (invoke fn derived r e j caught) s () t :=
  Runs.bind_iff.mpr ⟨_,_,isolate_iff.mpr ⟨ready fn derived ok,rfl⟩,proceeded image ok.result⟩

end JsProof.Test262.ResizeBatch
