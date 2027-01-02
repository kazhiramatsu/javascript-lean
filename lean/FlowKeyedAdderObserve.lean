import FlowKeyedAdderConstruct

/-!
Observe the wrapper's counter, log or receiver before evaluating the
expected expression. Prototype and size requests use the same heap and
collection table as the constructor that installed the receiver.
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


def actual (s : KeyedAdder.State) : Check → Query.Op V
  | .counter => fetch s.logs.counter fun n => .done (num n)
  | .length x => fetch (KeyedAdder.length s.logs x) .done
  | .node x i prop => fetch (atIndex s.logs x i prop) .done
  | .proto x => (isolate s.env (atom (.protoOf x))).bind fun pair => .done pair.1
  | .size x =>
    let c : KeyedTable.Call := ⟨.size,none,[]⟩
    (isolate s.env (KeyedTableComposition.normalOnly ⟨.leaf (.localVar x),[c]⟩)).bind
      fun pair => .done pair.1

theorem actual_eq (s : KeyedAdder.State) (c : Check) :
    Query.eval (actual s c) = left s c := by
  cases c with
  | counter => rw [actual,Query.lookup,left];rfl
  | length | node => exact Query.read _
  | proto => rw [actual,Query.bind,Query.run,atom_eq,left];rfl
  | size => rw [actual,Query.bind,Query.run,KeyedTableComposition.normal_eq,left];rfl

def compare (c : Check) (leaf : Leaf) : Plan Unit :=
  .read fun s =>
  ask (actual s c) fun v =>
  ask (isolate s.env (atom leaf)) fun (w,t) =>
    insist (decide (v = w)) (.write {s with env := t} (.done ()))

theorem compare_eq (c : Check) (leaf : Leaf) (s : KeyedAdder.State) :
    store (compare c leaf) s = same s c leaf := by
  rw [compare,store_read,ask_store,actual_eq,same]
  apply continue_eq;intro _
  rw [ask_store,Query.run,atom_eq]
  apply continue_eq;rintro ⟨_,_⟩
  rw [store_test];rfl

theorem same_iff {c : Check} {leaf : Leaf} :
    Trace (compare c leaf) s () t ↔ Same s c leaf t := by
  rw [Trace,store_trace,compare_eq]
  refine ⟨same_sound,?_⟩
  rintro ⟨v,u,first,second,rfl⟩
  exact repack first (repack second (repack (x := ()) (by rw [decide_eq_true rfl];rfl) rfl))

def compareList (items : List Leaf) : Plan Unit :=
  .read fun s =>
  insist (s.logs.buffers.contains "added") <|
  ask (isolate s.env (KeyedTableComposition.gather atom items)) fun (vs,t) =>
    insist (decide (s.logs.added = vs)) (.write {s with env := t} (.done ()))

theorem list_eq (items : List Leaf) (s : KeyedAdder.State) :
    store (compareList items) s = KeyedAdder.list s items := by
  rw [compareList,store_read,store_test,KeyedAdder.list]
  apply continue_eq;intro _
  rw [ask_store,Query.run,KeyedTableComposition.gather_eq atom_eq]
  apply continue_eq;rintro ⟨_,_⟩
  rw [store_test];rfl

theorem list_iff {items : List Leaf} :
    Trace (compareList items) s () t ↔ Compared s items t := by
  rw [Trace,store_trace,list_eq]
  refine ⟨list_sound,?_⟩
  rintro ⟨seen,u,got,rfl⟩
  exact repack (x := ()) (by rw [seen];rfl) (repack (KeyedTable.collected_iff.mpr got)
    (repack (x := ()) (by rw [decide_eq_true rfl];rfl) rfl))

end JsProof.Test262.KeyedAdderComposition
