import FlowKeyedAdderRealm

/-!
Resolve a direct argument against the current environment, or use a
previously materialized array without evaluating its elements again.
The argument itself determines the base budget.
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


def bindName (x : String) (v : V) : Plan Unit :=
  .read fun s =>
  insist (ObjectBox.lookup s.env.heap x).isNone <|
    .write {s with env := KeyedTable.assign s.env .mutableVar x v} (.done ())

theorem bind_eq (x : String) (v : V) (s : KeyedAdder.State) :
    store (bindName x v) s = KeyedAdder.bind s x v := by
  rw [bindName,store_read,store_test,KeyedAdder.bind];rfl

def declare (x : String) (leaf : Leaf) : Plan Unit :=
  .read fun s =>
  ask (isolate s.env (atom leaf)) fun (v,t) => .write {s with env := t} (bindName x v)

theorem declare_eq (x : String) (leaf : Leaf) (s : KeyedAdder.State) :
    store (declare x leaf) s = define s x leaf := by
  rw [declare,store_read,ask_store,Query.run,atom_eq,define]
  apply continue_eq;rintro ⟨v,t⟩
  rw [store_write,bind_eq]

def materialize (xs : List Item) : Plan Unit :=
  .read fun s =>
  insist s.input.isNone <|
  ask (isolate s.env (KeyedTableComposition.source (.array xs))) fun
    | (.iterable i n,t) => .write {s with env := t,input := some (i,n)} (.done ())
    | _ => .blocked "expected an iterable array"

theorem capture_eq (xs : List Item) (s : KeyedAdder.State) :
    store (materialize xs) s = capture s xs := by
  rw [materialize,store_read,store_test,capture]
  apply continue_eq;intro _
  rw [ask_store,Query.run,KeyedTableComposition.source_eq]
  apply continue_eq;rintro ⟨arg,t⟩;cases arg <;> rfl

def argument (s : KeyedAdder.State) : Feed → Query.Op (Source × KeyedTable.State)
  | .direct a => isolate s.env (KeyedTableComposition.source a)
  | .captured => fetch s.input fun (i,n) => .done (.iterable i n,s.env)

theorem argument_eq (s : KeyedAdder.State) (src : Feed) :
    Query.eval (argument s src) = input s src := by
  cases src with
  | direct => rw [argument,Query.run,KeyedTableComposition.source_eq,input]
  | captured => rw [argument,Query.lookup,input];rfl

def request (s : KeyedAdder.State) (t : KeyedTable.State) (b : Brand) (arg : Source) :
    KeyedConstruction.Request Engine :=
  ⟨t.heap,KeyedTable.ctor b,source arg,initial s t arg,context b,hooks⟩

end JsProof.Test262.KeyedAdderComposition
