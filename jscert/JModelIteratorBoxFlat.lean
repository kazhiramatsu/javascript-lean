import JModelIteratorBoxProbe
import JModelIteratorEagerRun
import JModelIteratorConcatScan

/-!
FlatMap creates a separate generator and mapper for each attempt. Collection of the accepted wrapper proceeds from the state of the rejected primitive.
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

def flat (mode : Bool) (g : Source) (wrapper : Bool) (x : Literal) : Code Memory (Actions × ObjectId) :=
  (Flow.Plan.action (fun h => IteratorStream.instantiate h g) "generator creation failed").bind fun
    | .object i => .read fun t =>
      let (id,u) := t.allocate func
      let a := actions mode (some ⟨id,wrapper,x⟩)
      .write u <| (start a i id).bind fun helperId => .done (a,helperId)
    | _ => .blocked "expected a generator object"

theorem flat_eq (mode : Bool) (g : Source) (wrapper : Bool) (x : Literal) (h : Memory) :
    effect (flat mode g wrapper x) h = (IteratorBox.flat mode h g wrapper x).map ConcatPlan.pack := by
  rw [flat,sequence,Flow.Linear.action,IteratorBox.flat]
  apply ConcatPlan.bind_map
  rintro ⟨v,t⟩
  cases v with
  | object i =>
    dsimp only
    rw [effect,effect,sequence,start_eq]
    apply ConcatPlan.bind_map
    rintro ⟨helperId,z⟩
    rfl
  | _ => rfl

theorem store_flat (mode : Bool) (g : Source) (wrapper : Bool) (x : Literal)
    (k : Actions × ObjectId → Code Memory Unit) (h : Memory) :
    store ((flat mode g wrapper x).bind k) h =
    (IteratorBox.flat mode h g wrapper x >>= fun p => store (k (p.1,p.2.1)) p.2.2) := by
  rw [store_bind,flat_eq]
  cases IteratorBox.flat mode h g wrapper x <;> rfl

def rejects (a : Actions) (i : ObjectId) : Code Memory Unit :=
  (IteratorCollect.method a i (.object i)).bind fun fn =>
    (IteratorCollect.openRecord a (.object i) fn).bind fun r =>
      (EagerPlan.drive (driver a) r 24 ⟨.collect [],0⟩).bind fun
        | .typeError => .read fun z => insist (!(data z).invalid) (.done ())
        | _ => .blocked "flatMap expected a non-object result"

theorem rejects_eq (a : Actions) (i : ObjectId) (h : Memory) :
    store (rejects a i) h = IteratorBox.Driver.rejects a h i := by
  rw [rejects,store_bind,IteratorCollect.method_eq,IteratorBox.Driver.rejects]
  apply continue_eq
  rintro ⟨fn,t⟩
  rw [store_bind,IteratorCollect.open_eq]
  apply continue_eq
  rintro ⟨r,u⟩
  rw [store_bind,EagerPlan.drive_eq]
  apply continue_eq
  rintro ⟨exit,z⟩
  cases exit with
  | typeError =>
    dsimp only
    rw [store_read,store_test]
    rfl
  | _ => rfl

def setup (mode : Bool) : Option NumberTest → Code Memory Unit
  | none => .done ()
  | some p => numberTest mode p

theorem setup_eq (mode : Bool) (n : Option NumberTest) :
    store (setup mode n) initial = IteratorBox.setup mode n := by
  cases n with
  | none => rfl
  | some p => exact number_eq _ _

def flatten (mode : Bool) (g : Source) (n : Option NumberTest) (x y : Literal)
    (xs : List Values.Datum) : Code Memory Unit :=
  (setup mode n).bind fun _ =>
    (flat mode g false x).bind fun (a,i) =>
      (rejects a i).bind fun _ =>
        (flat mode g true y).bind fun (b,j) =>
          IteratorCollect.compare b j (.object j) (xs.map Objects.Value.primitive)

theorem flatten_eq (mode : Bool) (g : Source) (n : Option NumberTest) (x y : Literal)
    (xs : List Values.Datum) :
    store (flatten mode g n x y xs) initial = IteratorBox.flatten mode g n x y xs := by
  rw [flatten,store_then,setup_eq,IteratorBox.flatten]
  apply continue_eq
  intro h
  rw [store_flat]
  apply continue_eq
  rintro ⟨a,i,t⟩
  dsimp only
  rw [store_then,rejects_eq]
  apply continue_eq
  intro u
  rw [store_flat]
  apply continue_eq
  rintro ⟨b,j,v⟩
  exact IteratorCollect.compare_eq _ _ _ _ _

end JsProof.JSCert.Registered.IteratorBoxing
