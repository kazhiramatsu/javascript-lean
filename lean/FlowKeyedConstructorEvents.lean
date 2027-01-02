import FlowKeyedConstructorBuild

/-!
Evaluate a changing input in a fresh register frame. After constructor
termination, check poisoning separately from exception identity and
the optional count. Preserve the original failure phase in the history.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedConstructorComposition
open Values Objects Flow.Linear KeyedConstructor
open GeneratorMeta (V key repack unpack)
open KeyedTable (Brand Leaf)
open Keyed.Constructor (Context End)
open ObjectBox (World)
open KeyedGate (Trace)
open KeyedSet (Enough)
variable {s t : KeyedConstructor.State} {h u : World} {x : Exercise}
  {out : End Registers} {fuel : Nat} {cmd : Cmd} {scope : KeyedConstructor.Scope}
  {xs ys : List Cmd} {p : KeyedConstructor.Program} {strict helpers : Bool}


abbrev Plan := Code KeyedConstructor.State

def input (s : KeyedConstructor.State) (arg : Option Leaf) : Query.Op Memory :=
  let h : Memory := ⟨s.heap.nodes,{symbols := s.symbols,count := s.count}⟩
  match arg with
  | none => .done h
  | some x =>
    (isolate (restore h) (KeyedTableComposition.atom x)).bind fun (v,t) =>
    .done ⟨t.heap.nodes,{h.extra with symbols := t.symbols, current := some v}⟩

theorem input_eq (s : KeyedConstructor.State) (arg : Option Leaf) :
    Query.eval (input s arg) = initial s arg := by
  cases arg with
  | none => rfl
  | some leaf =>
    unfold input initial
    dsimp only
    rw [Query.bind,Query.run,KeyedTableComposition.atom_eq,produce]
    let h : Memory := ⟨s.heap.nodes,{symbols := s.symbols,count := s.count}⟩
    cases KeyedTable.value (restore h) leaf <;> rfl

def record (x : Exercise) (out : End Registers) : Plan Unit :=
  insist (decide (out.heap.extra.invalid = false)) <|
  insist (decide (exception out = some x.expected)) <|
  insist (agree out.heap.extra.count x.count) <|
    modify fun s => done s out x.expected

theorem record_eq (x : Exercise) (out : End Registers) (s : KeyedConstructor.State) :
    store (record x out) s = observe s x out := by
  rw [record,store_test,observe]
  apply continue_eq;intro _
  rw [store_test];apply continue_eq;intro _
  rw [store_test];rfl

theorem observed : Trace (record x out) s () t ↔ Observed s x out t := by
  rw [Trace,store_trace,record_eq]
  refine ⟨observe_sound,?_⟩
  rintro ⟨valid,error,count,rfl⟩
  have same : agree out.heap.extra.count x.count = true := by
    cases hit : x.count with
    | none => rfl
    | some n => exact decide_eq_true (count n hit)
  exact repack (x := ()) (by rw [decide_eq_true valid];rfl)
    (repack (x := ()) (by rw [decide_eq_true error];rfl)
      (repack (x := ()) (by rw [same];rfl) rfl))

def request (x : Exercise) (scope : KeyedConstructor.Scope) (h : Memory) :
    KeyedConstruction.Request Registers :=
  ⟨(restore h).heap,KeyedTable.ctor x.brand,some scope.source.id,
    fun w => ⟨w.nodes,h.extra⟩,context x.brand,fun c => hooks c scope⟩

end JsProof.Test262.KeyedConstructorComposition
