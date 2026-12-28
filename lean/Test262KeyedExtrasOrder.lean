import Test262KeyedExtrasRead

/-!
The fresh log is observed as a stack of opaque records. Only value
and key fields are read and their order is the reverse of the forEach
callback order. The generic proof also covers stored tombstones.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedExtras
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Insert (Owner)
open KeyedTable (Brand Leaf Base Reply)
open ObjectBox (World)

open KeyedRequest (State Cmd)
open Keyed (Entry)

abbrev Stack := List Entry

def methodId := KeyedInsert.realm.nodes.length

def start : State :=
  let h := (KeyedInsert.realm.allocate (ObjectBox.functionObject 1)).2
  let proto := (KeyedInsert.prototype .map).put (key "forEach")
    (.data (.object methodId) true false true)
  {data := {heap := h.setNode (KeyedTable.proto .map) proto}}

def push : Keyed.Callback Stack Unit := fun stack e => some (none,e::stack)

def readRows (xs : Keyed.Table) (_ : Stack) := some xs

theorem pushes {xs : Keyed.Table} {es : Stack} {i : Nat}
    (ok : Keyed.Visits xs (.openAt i) es) (stack : Stack) :
    Keyed.ForEach (readRows xs) push stack i ⟨es,none,es.reverse ++ stack⟩ := by
  induction es generalizing i stack with
  | nil =>
    cases ok with
    | stop step => exact .finish rfl step
  | cons e es ih =>
    cases ok with
    | more step more =>
      rw [List.reverse_cons,List.append_assoc]
      exact Keyed.ForEach.more (read := readRows xs) (callback := push)
        (s := stack) (t := e::stack) (r := ⟨es,none,es.reverse ++ (e::stack)⟩)
        rfl step rfl (ih more (e::stack))

theorem collected (xs : Keyed.Table) :
    Keyed.ForEach (readRows xs) push [] 0 ⟨Keyed.elements xs,none,(Keyed.elements xs).reverse⟩ := by
  have ok := pushes (Keyed.visits_all xs) []
  rw [List.append_nil] at ok
  exact ok

def expected (s : State) : Leaf → Option V
  | .literal d => some (.primitive d)
  | .localVar x => ObjectBox.lookup s.data.heap x
  | _ => none

def agree (s : State) : List Observation → Stack → Bool
  | [],_ => true
  | _::_,[] => false
  | o::os,e::es =>
    decide (expected s o.expectedValue = some e.value) &&
    decide (expected s o.expectedKey = some e.key) &&
    agree s os es

inductive Popped (s : State) : List Observation → Stack → Prop
  | nil : Popped s [] es
  | more : expected s o.expectedValue = some e.value → expected s o.expectedKey = some e.key →
    Popped s os es → Popped s (o::os) (e::es)

theorem agree_iff {s : State} {os : List Observation} {es : Stack} :
    agree s os es = true ↔ Popped s os es := by
  constructor
  · intro ok
    induction os generalizing es with
    | nil => exact .nil
    | cons _ _ ih =>
      cases es with
      | nil => cases ok
      | cons =>
        obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨v,k⟩ := Bool.and_eq_true_iff.mp first
        exact .more (of_decide_eq_true v) (of_decide_eq_true k) (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | more v k _ ih => rw [agree,decide_eq_true v,decide_eq_true k,ih];rfl

def unbound (s : State) (p : Order) :=
  (ObjectBox.lookup s.data.heap p.stack).isNone && (ObjectBox.lookup s.data.heap p.cursor).isNone

def order (p : Order) : Option Unit := do
  let s ← KeyedRequest.execute start p.setup
  guard (unbound s p)
  let id ← KeyedTable.bound s.data p.owner
  let ⟨.map,xs⟩ ← s.data.table id | none
  KeyedTable.verifyRead s.data.heap id (key "forEach") (.object methodId)
  guard (agree s p.pops (Keyed.elements xs).reverse)

def Ordered (p : Order) := ∃ s i xs log,
  KeyedRequest.Steps start p.setup s ∧ unbound s p = true ∧
  ObjectBox.lookup s.data.heap p.owner = some (.object i) ∧ s.data.table i = some ⟨.map,xs⟩ ∧
  ClassBoxed.Data s.data.heap i (key "forEach") (.object methodId) ∧
  Keyed.ForEach (readRows xs) push [] 0 ⟨Keyed.elements xs,none,log⟩ ∧
  Popped s p.pops log

theorem order_iff {p : Order} : order p = some () ↔ Ordered p := by
  constructor
  · intro ok
    obtain ⟨_,setup,more⟩ := unpack ok
    obtain ⟨_,fresh,more⟩ := unpack more
    obtain ⟨_,found,more⟩ := unpack more
    obtain ⟨⟨b,xs⟩,rows,more⟩ := unpack more
    cases b <;> try cases more
    obtain ⟨⟨⟩,verified,done⟩ := unpack more
    exact ⟨_,_,_,_,KeyedRequest.steps_iff.mp setup,guarded fresh,KeyedTable.bound_iff.mp found,
      rows,KeyedTable.verify_iff.mp verified,collected xs,agree_iff.mp (guarded done)⟩
  · rintro ⟨s,i,xs,log,setup,fresh,found,rows,verified,ran,popped⟩
    have eq := ran.deterministic (collected xs)
    cases eq
    refine repack (KeyedRequest.steps_iff.mpr setup) ?_
    rw [fresh]
    refine repack (show guard true = some () from rfl) (repack (KeyedTable.bound_iff.mpr found)
      (repack rows (repack (KeyedTable.verify_iff.mpr verified) ?_)))
    rw [agree_iff.mpr popped]
    rfl
end JsProof.Test262.KeyedExtras
