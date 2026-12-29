import Test262IteratorJoinSyntax

/-!
Fresh array values iterators share the proposal method through
their prototype. A literal iterator instead borrows the method via
Iterator.prototype.join.call. Own next and return descriptors are
independent, so a return getter is distinguishable from a call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorJoin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Assignment.Closing (Hooks returnKey)
open Iteration
open Keyed.Constructor (nextKey)
open IteratorDraft (arrayProto valuesId arrayIterProto)
open GeneratorMeta (ascii fn hidden)

def getter (i : ObjectId) := Descriptor.accessor (some i) none true true

def members (src : Source) : List (Key × Descriptor) :=
  let n := match src.next with
    | .sequence .. | .getter | .getterError => getter nextGet
    | _ => Descriptor.fresh (.object nextFn)
  let r := match src.finish with
    | .get => [(returnKey,getter closeGet)]
    | .call => [(returnKey,.fresh (.object closeFn))]
    | .missing => []
  (nextKey,n)::r

def routine : Object := {prototype:=some 1}
def textObject : Object := {prototype := some 0,properties :=
  [(Objects.Conversion.toStringKey,.fresh (.object textFn))]}

def fresh : Memory :=
  let base := IteratorDraft.realm.setNode arrayIterProto
    {prototype:=some IteratorDraft.base,properties:=[hidden "next" (.object nextFn) true]}
  ⟨base.nodes ++ [routine,routine,routine,routine,routine,textObject,
    fn 1 "Test262Error" 1 [GeneratorMeta.link errorProto true],
    {prototype:=some 0,properties:=[hidden "constructor" (.object testError) true]}],{}⟩

def activate (h : Memory) (i : ObjectId) : Memory :=
  {h with extra:={h.extra with receiver:=some i}}

def array (h : Memory) (items : List Item) : Option (ObjectId × Memory) := do
  let obj ← Arrays.literal (some arrayProto) (items.map fun x => some x.value)
  let (a,t) := h.allocate obj
  let .object f ← Indexed.read t a (key "values") | none
  guard (f == valuesId)
  let (i,t) := t.allocate {prototype:=some arrayIterProto}
  let w := Indexed.start t a .value
  return (i,activate {t with extra:={t.extra with cursor:=w.cursor}} i)

def setup : Init → Option Memory
  | .arrays => some fresh
  | .object src =>
    let (i,t) := fresh.allocate {prototype:=some 0,properties:=members src}
    some (activate t i)
  | .borrow => do return (← array fresh []).2

def methodAt (h : Memory) (receiver : V) (owner : ObjectId) : Option (V × Memory) := do
  let .object method ← Indexed.read h owner (key "join") | none
  guard (method == IteratorDraft.Method.join.id)
  return (receiver,h)

def select (h : Memory) (self : Receiver) : Option (V × Memory) := do
  let (receiver,owner,t) ← match self with
    | .values xs => do
      let (i,t) ← array h xs
      some (Objects.Value.object i,i,t)
    | .direct => do some (Objects.Value.object (← h.extra.receiver),IteratorDraft.base,h)
    | .primitive d => do some (Objects.Value.primitive d,← h.extra.receiver,h)
    | .symbol => do some (Objects.Value.symbol 1,← h.extra.receiver,h)
  methodAt t receiver owner

def raised (h : Memory) : Response :=
  let (e,u) := h.allocate {prototype:=some errorProto}
  (.throwValue (.object e),u)

theorem error_read (h : Memory) :
    let e := h.allocate {prototype:=some errorProto}
    h.node e.1 = none ∧ e.2.node e.1 = some {prototype:=some errorProto} ∧
    e.2.extra = h.extra :=
  ⟨h.allocate_fresh _,h.node_allocate _,rfl⟩

theorem method_iff {h : Memory} {v i} :
    methodAt h v i = some (v,h) ↔
      Indexed.read h i (key "join") = some (.object IteratorDraft.Method.join.id) := by
  constructor
  · intro ok
    obtain ⟨m,read,done⟩ := unpack ok
    cases m with
    | primitive | symbol => cases done
    | object method =>
      obtain ⟨_,checked,_⟩ := unpack done
      have eq : method = IteratorDraft.Method.join.id := Nat.eq_of_beq_eq_true (guarded checked)
      rw [read,eq]
  · intro e;rw [methodAt,e];rfl

theorem direct_method {i} {h : Memory} (ok : h.extra.receiver = some i) :
    select h .direct = some (.object i,h) ↔
      Indexed.read h IteratorDraft.base (key "join") = some (.object IteratorDraft.Method.join.id) := by
  rw [select,ok]
  exact method_iff

end JsProof.Test262.IteratorJoin
