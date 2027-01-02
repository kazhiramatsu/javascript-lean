import FlowTypedSetCopyRead
import Test262TypedSetTablesNumeric

/-! Conversion copy. Preserve the original image for aliased views,
read the currently visible source lane, and encode in the destination
format. No source value is recoded for the equal-kind route. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetTablesComposition
open TypedSetTables
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Transfer (rawOps remote End)
open Objects.DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Family Factory Features)
open Flow.Linear (Code machine expansion effect sequence fetch require)
open DataViewFlow (Trace)
open GeneratorMeta (V)
open ByteConversions (Column atIndex)
variable {h t : Bytes} {a b : Witness} {i j n m : Nat} {v : V} {le : Bool}
  {xs ys : Column}
open Flow.Linear (store store_effect isolate isolate_eq)
open TypedArrayIndex (region converted)
open TypedArrayResize (format)
open Objects (Heap)

def write (b : Witness) (le : Bool) (j : Nat) (x : Values.Datum) : Code Bytes Unit :=
  fetch ((format b.view.element).encode (converted b.view.element x)) fun result =>
    .read fun t => .write ((region b le j).write result.1 t) (.done ())

theorem write_effect (b : Witness) (le : Bool) (j : Nat) (x : Values.Datum) (t : Bytes) :
    store (write b le j x) t = writeOne b le j x t := by
  rw [write,writeOne]
  apply Flow.Linear.store_lookup
  rintro ⟨word,nan⟩
  rfl

def convert (a b : Witness) (le : Bool) (h : Bytes) : Nat → Nat → Nat → Code Bytes Unit
  | _,_,0 => .done ()
  | i,j,n+1 => .read fun t =>
    match (Snapshot.mk a le (active a b h t)).value i with
    | .primitive x => (write b le j x).bind fun _ => convert a b le h (i+1) (j+1) n
    | _ => .blocked "non-primitive element"

theorem convert_effect (a b : Witness) (le : Bool) (h : Bytes) (i j n : Nat) (t : Bytes) :
    store (convert a b le h i j n) t = recode a b le h i j n t := by
  induction n generalizing t i j with
  | zero => rfl
  | succ n ih =>
    rw [convert,Flow.Linear.store_read,recode]
    cases (Snapshot.mk a le (active a b h t)).value i with
    | primitive x =>
      exact Flow.Linear.store_after (write_effect b le j x t) (fun g => ih _ _ g)
    | _ => rfl

def copy (a b : Witness) (le : Bool) (dst i src n : Nat) :
    Code (Heap Bytes) (Objects.Completion Unit) :=
  require (dst = b.id ∧ src = a.id ∧ a.view.element ≠ b.view.element) <| .read fun h =>
    (isolate h.extra (convert a b le h.extra 0 i n)).bind fun result =>
      .write {h with extra:=result.2} (.done (.normal ()))

theorem copy_effect (a b : Witness) (le : Bool) (dst i src n : Nat) (g : Heap Bytes) :
    effect (copy a b le dst i src n) g = (ops a b le).copy g dst i src n := by
  rw [copy,Flow.Linear.require_eq,ops]
  dsimp only
  apply Flow.Linear.continue_eq
  intro _
  rw [effect,sequence,isolate_eq,store_effect,convert_effect]
  cases recode a b le g.extra 0 i n g.extra <;> rfl

def port (a b : Witness) (le : Bool) : Flow.TypedTransfer.Port Bytes :=
  { Flow.TypedTransfer.standard (ops a b le) with copy := copy a b le }

theorem models (a b : Witness) (le : Bool) :
    Flow.TypedTransfer.Models (port a b le) (ops a b le) :=
  let base := Flow.TypedTransfer.standard_models (ops a b le)
  ⟨base.fire,base.number,base.box,base.put,copy_effect a b le⟩

end JsProof.Test262.TypedSetTablesComposition
