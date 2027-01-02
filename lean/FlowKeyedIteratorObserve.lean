import FlowKeyedIteratorNext

/-!
Look up iterator result fields and any nested array indices in order.
Prototype comparisons start by actually constructing the collection
and retain the resulting heap after the read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedIteratorComposition
open Values Objects Flow.Linear KeyedIterator
open GeneratorMeta (V key flag num)
open ObjectBox (World)
open KeyedTable (Brand Binding Leaf)
open Keyed (Entry Scan)
open KeyedGate (Trace)
variable {s t : KeyedIterator.State} {h u : KeyedTable.State} {x coll : String}
  {i : ObjectId} {v : V} {view w : View} {it : KeyedIterator.Iterator}
  {scan : Scan} {table : Keyed.Table} {dest : Dest} {cmd : Command} {strict : Bool}
  {xs ys : List Command} {p : KeyedIterator.Program}


def readSub (h : World) (v : V) : Option Key → Query.Op V
  | none => .done v
  | some k =>
    match v with
    | .object i => fetch (ObjectBox.read h i k) .done
    | _ => .blocked "expected pair object"

theorem read_eq (h : World) (v : V) (k : Option Key) :
    Query.eval (readSub h v k) = KeyedIterator.inspect h v k := by
  cases k with
  | none => rfl
  | some k =>
    cases v with
    | object => exact Query.read _
    | _ => rfl

def fieldValue (h : KeyedTable.State) (x : String) (field : Field) : Query.Op V :=
  fetch (KeyedTable.bound h x) fun i =>
  fetch (ObjectBox.read h.heap i (mainKey field)) fun v =>
    readSub h.heap v (sub field)

theorem field_eq (h : KeyedTable.State) (x : String) (field : Field) :
    Query.eval (fieldValue h x field) = observe h x field := by
  rw [fieldValue,Query.lookup,observe]
  apply continue_eq;intro i
  rw [Query.lookup];apply continue_eq;intro v;exact read_eq ..

theorem field_iff {field : Field} : Trace (fieldValue h x field) () v () ↔ Observed h x field v := by
  rw [Trace,Query.trace,field_eq,observe_iff]

def sameMethod (h : KeyedTable.State) (b : Brand) (v : View) (c : Brand) (w : View) :
    Query.Op Unit :=
  fetch (ObjectBox.read h.heap (KeyedTable.proto b) (key v.label)) fun
    | .object i => KeyedTableComposition.expect h.heap (KeyedTable.proto c) (key w.label) (.object i)
    | _ => .blocked "expected method identity"

theorem same_eq (h : KeyedTable.State) (b : Brand) (v : View) (c : Brand) (w : View) :
    Query.eval (sameMethod h b v c w) = aliases h b v c w := by
  rw [sameMethod,Query.lookup,aliases]
  apply continue_eq;intro result
  cases result with
  | object => exact KeyedTableComposition.expect_eq ..
  | _ => rfl

def prototypeCheck (b c : Brand) : Inner Unit :=
  (KeyedTableComposition.constructPlan (.direct b) .omit).bind fun
    | .object i =>
      .read fun t =>
      fetch (Lineage.objectGet ObjectBox.realm t.heap (.object i)) fun
        | (.normal (.object p),h) =>
          .write {t with heap := h}
            (ask (KeyedTableComposition.expect h (KeyedTable.ctor c) (key "prototype") (.object p))
              fun _ => .done ())
        | _ => .blocked "expected object prototype"
    | _ => .blocked "expected constructed collection"

theorem prototype_eq (h : KeyedTable.State) (b c : Brand) :
    store (prototypeCheck b c) h = parent h b c := by
  rw [prototypeCheck,parent]
  apply store_on (KeyedTableComposition.construct_eq ..)
  intro v t
  cases v with
  | object i =>
    rw [store_read]
    apply store_lookup
    rintro ⟨r,u⟩
    cases r with
    | normal v =>
      cases v with
      | object p =>
        dsimp only
        rw [store_write,ask_eq,KeyedTableComposition.expect_eq];rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem prototype_iff {b c : Brand} : Trace (prototypeCheck b c) h () u ↔ Parent h b c u := by
  rw [Trace,store_trace,prototype_eq,parent_iff]

end JsProof.Test262.KeyedIteratorComposition
