import JModelIteratorGateEnter
import Test262IteratorCounterMethods
import Test262IteratorBox

/-!
Callback validation is shared by the counter and flatMap profiles. A helper object is allocated only after the callable check and the receiver’s next lookup, with a fresh suspended frame in that heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorBoxing
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorBox.Driver (Actions driver)
open IteratorTrace (Cell Memory data)
open IteratorStream (iteratorKey)
open GeneratorMeta (V)
open IteratorPlan (Method staticRead iterProto iterCtor)
open IteratorBox (Literal initial Probe NumberTest actions numberProto numberEntries)
open IteratorBox.Driver (core context)
open IteratorFrom (cfg stringFn stringProto func)
open IteratorStream (Source)
open IteratorTrace (localValue setLocal)
open GeneratorMeta (key)

def prepare (a : Actions) (m : Method) (i fn : ObjectId) : Code Memory Record :=
  .read fun h => insist (decide (staticRead h i (key m.label) = some (.object m.id))) <|
    (IteratorGate.enter (context a) .fixed .function (.object fn) (.object i)).bind fun
      | .normal (none,r) => .read fun t => insist (!(data t).invalid) (.done r)
      | _ => .blocked "helper callback or iterator record is invalid"

theorem prepare_eq (a : Actions) (m : Method) (i fn : ObjectId) (h : Memory) :
    effect (prepare a m i fn) h = IteratorCounter.prepare a m h i fn := by
  rw [prepare,effect,Flow.Linear.test,IteratorCounter.prepare]
  apply continue_eq
  rintro ⟨⟩
  rw [sequence,IteratorGate.enter_eq]
  apply continue_eq
  rintro ⟨r,t⟩
  cases r with
  | normal x =>
    obtain ⟨limit,r⟩ := x
    cases limit with
    | none => dsimp only; rw [effect,Flow.Linear.test]; rfl
    | some => rfl
  | _ => rfl

def helper (r : Record) (op : Iteration.Helper.Op) : Code Memory ObjectId :=
  .read fun t =>
    let (id,u) := t.allocate {prototype := some IteratorTrace.helperProto}
    .write (IteratorTrace.setFrame u id ⟨r,⟨op,0⟩,.suspendedStart⟩) (.done id)

theorem helper_eq (r : Record) (op : Iteration.Helper.Op) (t : Memory) :
    effect (helper r op) t =
      some (t.nodes.length,(IteratorTrace.createHelper t r op).2) := rfl

def start (a : Actions) (i fn : ObjectId) : Code Memory ObjectId :=
  (prepare a .flatMap i fn).bind fun r => helper r (.flatMap fn)

theorem start_eq (a : Actions) (i fn : ObjectId) (h : Memory) :
    effect (start a i fn) h = IteratorBox.Driver.start a h i fn := by
  have shift {A B C : Type} (x : Option A) (f : A → Option B) (g : B → Option C) :
      ((x >>= f) >>= g) = (x >>= fun y => f y >>= g) := by cases x <;> rfl
  rw [start,sequence,prepare_eq,IteratorCounter.prepare,IteratorBox.Driver.start,shift]
  apply continue_eq
  rintro ⟨⟩
  rw [shift]
  apply continue_eq
  rintro ⟨r,t⟩
  cases r with
  | normal x =>
    obtain ⟨limit,r⟩ := x
    cases limit with
    | none =>
      dsimp only
      rw [shift]
      rfl
    | some => rfl
  | _ => rfl

end JsProof.JSCert.Registered.IteratorBoxing
