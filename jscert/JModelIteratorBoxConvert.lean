import JModelIteratorBoxReceiver
import JModelIteratorFromHandle
import JModelIteratorCollectStore

/-!
A numeric primitive is rejected before its installed method can be looked up. A successful conversion checks the Iterator prototype on the resulting heap and prohibits a wrapper slot in this profile.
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

open IteratorShape (fromId)

def fromValue (mode : Bool) (v : V) : Code Memory (Objects.Completion Iteration.From.Handle) :=
  .read fun h =>
    insist (decide (staticRead h iterCtor (key "from") = some (.object fromId))) <|
      IteratorConversion.run (core (actions mode none)) cfg v

def rejectNumber (mode : Bool) (n : Values.Number) : Code Memory Unit :=
  (fromValue mode (.primitive (.number n))).bind fun
    | .typeError => .done ()
    | _ => .blocked "expected a TypeError for a numeric primitive"

theorem reject_eq (mode : Bool) (n : Values.Number) (h : Memory) :
    store (rejectNumber mode n) h = IteratorBox.rejectNumber mode h n := by
  rw [rejectNumber,store_bind,fromValue,effect,Flow.Linear.test,IteratorBox.rejectNumber]
  cases decide (staticRead h iterCtor (key "from") = some (.object fromId)) <;> rfl

theorem rejected {mode : Bool} {h z : Memory} {n : Values.Number}
    (ran : Ends (rejectNumber mode n) h () z) : z = h :=
  (IteratorBox.rejected_unchanged ((reject_eq _ _ _).symm.trans (store_iff.mp (relation.mp ran)))).1.symm

def convert (mode : Bool) (v : V) : Code Memory ObjectId :=
  (fromValue mode v).bind fun
    | .normal w => .read fun t =>
      insist (decide (staticRead t iterCtor (key "prototype") = some (.object iterProto))) <|
        insist (w.slot.isNone && !(data t).invalid) (.done w.id)
    | _ => .blocked "Iterator.from did not complete normally"

theorem convert_eq (mode : Bool) (v : V) (h : Memory) :
    effect (convert mode v) h = IteratorBox.convert mode h v := by
  rw [convert,sequence,fromValue,effect,Flow.Linear.test,IteratorBox.convert]
  have shift {A B C : Type} (x : Option A) (f : A → Option B) (g : B → Option C) :
      ((x >>= f) >>= g) = (x >>= fun y => f y >>= g) := by cases x <;> rfl
  rw [shift]
  apply continue_eq
  rintro ⟨⟩
  rw [IteratorConversion.run_eq]
  apply continue_eq
  rintro ⟨r,t⟩
  cases r with
  | normal w =>
    dsimp only
    rw [effect,Flow.Linear.test,Flow.Linear.test]
    rfl
  | _ => rfl

def collect (mode : Bool) (v : V) (xs : List Values.Datum) : Code Memory Unit :=
  (convert mode v).bind fun i =>
    IteratorCollect.compare (actions mode none) i (.object i) (xs.map Objects.Value.primitive)

theorem collect_eq (mode : Bool) (v : V) (xs : List Values.Datum) (h : Memory) :
    store (collect mode v xs) h = IteratorBox.collect mode h v xs := by
  rw [collect,store_bind,convert_eq,IteratorBox.collect]
  apply continue_eq
  rintro ⟨i,t⟩
  exact IteratorCollect.compare_eq _ _ _ _ _

end JsProof.JSCert.Registered.IteratorBoxing
