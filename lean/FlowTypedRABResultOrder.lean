import FlowTypedRABResultRead

/-! Allocate the mapped destination before the first callback and
the filtered destination after the last. Realize each destination
column by the existing byte writer and keep its exact event trail. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeResults
open TypedRABResult (Operation Query callback inputs result plan Reads StoredResult Order Equality)
open TypedRABCallback (Memory initial sink)
open IteratorRegrow (Views)
open IteratorResize (Buffer Region Image)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow.Callback
open Flow (Runs)
open Objects.ArrayCallback (Trail)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Values (Datum)
open GeneratorMeta (V)
open TypedArrayResize (format)
open ByteConversions (Column atIndex)
open DataViewFlow (Trace)
variable {q : Query} {op : Operation} {vs : Views} {e : Element} {le big derived : Bool}
  {b : Block} {r : Region} {s : Buffer} {i n : Nat} {xs ys : Column}
  {t : Trail TypedRABCallback.State}
open ResizeClosure (create create_iff store store_iff)
open TypedArrayFactoryComposition (followed)
open Objects.TypedArrays (Witness)

def before (op : Operation) (w : Witness) (n : Nat) (derived : Bool) : Code Unit Unit :=
  match op with
  | .mapping => create w n derived
  | .filtering => .done ()

def after (op : Operation) (w : Witness) (n : Nat) (derived : Bool) : Code Unit Unit :=
  match op with
  | .mapping => .done ()
  | .filtering => create w n derived

def perform (op : Operation) (r : Region) (s : Buffer) (e : Element) (le : Bool)
    (b : Block) (n : Nat) (xs : Column) (derived : Bool) :
    Code Unit (Trail TypedRABCallback.State) :=
  let w := r.record e b
  (before op w n derived).bind fun _ =>
    (visit op r s (format e).big n xs).bind fun t =>
      (after op w (result t).length derived).bind fun _ =>
        (store e le (result t).length (result t)).bind fun _ => .done t

theorem performed : Trace (perform op r s e le b n xs derived) () t () ↔
    Trace (before op (r.record e b) n derived) () () () ∧
    Trace (visit op r s (format e).big n xs) () t () ∧
    Trace (after op (r.record e b) (result t).length derived) () () () ∧
    Trace (store e le (result t).length (result t)) () () () := by
  rw [perform,followed]
  apply and_congr Iff.rfl
  rw [Trace,Flow.VM.execution_iff,Runs.bind_iff]
  constructor
  · rintro ⟨trail,⟨⟩,ran,left⟩
    obtain ⟨⟨⟩,⟨⟩,made,right⟩ := Runs.bind_iff.mp left
    obtain ⟨⟨⟩,⟨⟩,writes,last⟩ := Runs.bind_iff.mp right
    cases last
    exact ⟨Flow.VM.execution_iff.mpr ran,Flow.VM.execution_iff.mpr made,
      Flow.VM.execution_iff.mpr writes⟩
  · rintro ⟨ran,made,writes⟩
    exact ⟨t,(),Flow.VM.execution_iff.mp ran,
      Runs.bind_iff.mpr ⟨(),(),Flow.VM.execution_iff.mp made,
        Runs.bind_iff.mpr ⟨(),(),Flow.VM.execution_iff.mp writes,.done⟩⟩⟩

theorem written (ok : StoredResult op e le t) :
    Trace (store e le (result t).length (result t)) () () () := by
  obtain ⟨mem,filled,read,_⟩ := ok.stored
  exact store_iff.mpr ⟨rfl,mem,filled,read⟩

theorem installed (visits : Reads op r s e le b n xs t)
    (writes : Trace (store e le (result t).length (result t)) () () ()) :
    StoredResult op e le t := by
  obtain ⟨_,mem,put,read⟩ := store_iff.mp writes
  refine ⟨(TypedRABResult.convertible visits.scalars).1,mem,put,read,?_⟩
  rintro rfl i d found
  obtain ⟨y,increment,hit⟩ := visits.checks.2.2.2 i d found
  exact ⟨y,increment,read _ _ hit⟩

theorem order_iff (image : Image e le s b) (live : r.length s.size = some n) :
    Trace (perform op r s e le b n xs derived) () t () ↔
    ∃ prior later, Order e le r s b n xs derived t op prior later := by
  rw [performed,reads_iff image live]
  constructor
  · rintro ⟨first,visits,last,writes⟩
    have dst := installed visits writes
    cases op with
    | mapping => exact ⟨_,_,.mapping (create_iff.mp first) visits dst⟩
    | filtering => exact ⟨_,_,.filtering visits (create_iff.mp last) dst⟩
  · rintro ⟨_,_,old⟩
    cases old with
    | mapping made steps target =>
      exact ⟨create_iff.mpr made,steps,Flow.VM.execution_iff.mpr .done,written target⟩
    | filtering steps made target =>
      exact ⟨Flow.VM.execution_iff.mpr .done,steps,create_iff.mpr made,written target⟩

end JsProof.Test262.ResizeResults
