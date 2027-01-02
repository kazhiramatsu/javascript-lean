import FlowKeyedAdderObserve

/-!
Check a logged pair against the materialized input. Require the row
and bounded source index first, then read length, key and value in that
order from the actual array.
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


def comparePair (i j : Nat) : Plan Unit :=
  .read fun s =>
  fetch (nth s.logs.results i) fun r =>
  insist (decide (r.monitor = .pairs)) <|
  fetch s.input fun (arr,n) =>
  insist (decide (j < n)) <|
  fetch (ObjectBox.read s.env.heap arr (Assign.indexKey j)) fun
    | .object p =>
      ask (expect s.env.heap p Assign.lengthKey (num 2)) fun _ =>
      ask (expect s.env.heap p (Assign.indexKey 0) r.k) fun _ =>
      ask (expect s.env.heap p (Assign.indexKey 1) r.v) fun _ => .done ()
    | _ => .blocked "expected a pair array"

theorem pair_eq (i j : Nat) (s : KeyedAdder.State) :
    store (comparePair i j) s = KeyedAdder.pair s i j := by
  rw [comparePair,store_read,KeyedAdder.pair]
  apply store_lookup;intro r
  rw [store_test];apply continue_eq;intro _
  apply store_lookup;rintro ⟨arr,n⟩
  rw [store_test];apply continue_eq;intro _
  apply store_lookup;intro v
  cases v with
  | object p =>
    dsimp only
    rw [ask_store,expect_eq];apply continue_eq;intro _
    rw [ask_store,expect_eq];apply continue_eq;intro _
    rw [ask_store,expect_eq];rfl
  | _ => rfl

theorem pair_iff {i j : Nat} :
    Trace (comparePair i j) s () t ↔ KeyedAdder.Pair s i j ∧ t = s := by
  rw [Trace,store_trace,pair_eq]
  refine ⟨pair_sound,?_⟩
  rintro ⟨⟨r,arr,n,p,got,mode,src,lt,read,len,k,v⟩,rfl⟩
  refine repack got (repack (x := ()) (by rw [decide_eq_true mode];rfl) (repack src ?_))
  refine repack (x := ()) (by rw [decide_eq_true lt];rfl) (repack (ClassBoxed.data_iff.mpr read) ?_)
  exact repack (KeyedTable.verify_iff.mpr len) (repack (KeyedTable.verify_iff.mpr k)
    (repack (KeyedTable.verify_iff.mpr v) rfl))

end JsProof.Test262.KeyedAdderComposition
