import FlowKeyedConstructorBuild
import FlowKeyedTableCommands
import Test262KeyedAdder

/-!
Store the native adder under its lexical name before any replacement.
Forwarding checks both the saved function identity and its inherited
call property. A throwing getter, an absent method and a forwarding
wrapper install distinct property descriptors.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedAdderComposition
open Values Objects Flow.Linear KeyedAdder
open GeneratorMeta (V key num repack unpack)
open KeyedTable (Brand Leaf Item Initial Source)
open KeyedConstructor (ErrorName methodKey)
open KeyedTableComposition (expect expect_eq atom atom_eq)
open KeyedConstruction (ask_store)
open Keyed.Constructor (Context End)
open ObjectBox (World)
open KeyedGate (Trace)
open KeyedSet (Enough)
variable {s t : KeyedAdder.State} {x : String} {b : Brand} {src : Feed}
  {name : Option String} {raises : Option ErrorName} {out : End Engine} {fuel : Nat} {cmd : Cmd}
  {xs ys : List Cmd} {p : KeyedAdder.Program} {strict helpers : Bool}


abbrev Plan := Code KeyedAdder.State

def saveMethod (x : String) (b : Brand) : Plan Unit :=
  .read fun s =>
  insist (ObjectBox.lookup s.env.heap x).isNone <|
  fetch (ObjectBox.read s.env.heap (KeyedTable.proto b) (methodKey b)) fun v =>
    insist (decide (v = .object (native b))) <|
    .write (s.setHeap (ObjectBox.put s.env.heap x v)) (.done ())

theorem remember_eq (x : String) (b : Brand) (s : KeyedAdder.State) :
    store (saveMethod x b) s = remember s x b := by
  rw [saveMethod,store_read,store_test,remember]
  apply continue_eq;intro _
  apply store_lookup;intro _
  rw [store_test];rfl

def original (s : KeyedAdder.State) (x : String) (b : Brand) : Query.Op Unit :=
  fetch (ObjectBox.lookup s.env.heap x) fun v =>
  insist (decide (v = .object (native b))) <|
  expect s.env.heap (native b) (key "call") (.object KeyedTable.callId)

theorem original_eq (s : KeyedAdder.State) (x : String) (b : Brand) :
    Query.eval (original s x b) = verified s x b := by
  rw [original,Query.lookup,verified]
  apply continue_eq;intro _
  rw [Query.test];apply continue_eq;intro _;exact expect_eq ..

theorem original_iff : Trace (original s x b) () () () ↔ Verified s x b := by
  rw [Trace,Query.trace,original_eq,verified_iff]

def put (h : World) (b : Brand) (v : V) (k : World → Plan Unit) : Plan Unit :=
  (isolate h (KeyedConstructorComposition.patch (KeyedTable.proto b) (methodKey b) v)).bind
    fun (_,u) => k u

theorem put_eq (h : World) (b : Brand) (v : V) (k : World → Plan Unit) (s : KeyedAdder.State) :
    store (put h b v k) s = (write h b v >>= fun u => store (k u) s) := by
  rw [put,store_bind,isolate_eq,store_effect,KeyedConstructorComposition.patch_eq,write]
  cases KeyedConstructor.patch h (KeyedTable.proto b) (methodKey b) v <;> rfl

def patch (b : Brand) : Change → Plan Unit
  | .null => .read fun s =>
    put s.env.heap b (.primitive .null) fun h => .write (s.setHeap h) (.done ())
  | .getter e => .read fun s =>
    insist (s.hook.isNone && supports s e) <|
      let (fn,t) := s.env.heap.allocate (ObjectBox.functionObject 0)
      fetch (ClassBuild.define t (KeyedTable.proto b) (methodKey b)
        (.accessor (some fn) none false true)) fun h =>
        .write {(s.setHeap h) with hook := some (.getter fn e)} (.done ())
  | .wrap m => .read fun s =>
    insist (s.hook.isNone && s.logs.ready m.monitor) <|
    ask (original s m.original b) fun _ =>
      let arity := match m.monitor with | .pairs | .entries => 2 | _ => 1
      let (fn,t) := s.env.heap.allocate (ObjectBox.functionObject arity)
      put t b (.object fn) fun h =>
        .write {(s.setHeap h) with hook := some (.wrap fn m)} (.done ())
  | .restore x => .read fun s =>
    ask (original s x b) fun _ =>
      put s.env.heap b (.object (native b)) fun h => .write (s.setHeap h) (.done ())

theorem patch_eq (b : Brand) (change : Change) (s : KeyedAdder.State) :
    store (patch b change) s = KeyedAdder.update s b change := by
  cases change with
  | null => rw [patch,store_read,put_eq,KeyedAdder.update];rfl
  | getter =>
    rw [patch,store_read,store_test,KeyedAdder.update]
    apply continue_eq;intro _
    rw [store_fetch];rfl
  | wrap =>
    rw [patch,store_read,store_test,KeyedAdder.update]
    apply continue_eq;intro _
    rw [ask_store,original_eq]
    apply continue_eq;intro _
    rw [put_eq];rfl
  | restore =>
    rw [patch,store_read,ask_store,original_eq,KeyedAdder.update]
    apply continue_eq;intro _
    rw [put_eq];rfl

end JsProof.Test262.KeyedAdderComposition
