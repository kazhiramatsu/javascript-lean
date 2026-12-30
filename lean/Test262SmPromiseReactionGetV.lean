import Test262SmPromiseReactionAll
import ObjectInvoke

/-!
Strict mode keeps the numeric receiver for both calls. Invocation evaluates GetV via a Number wrapper and threads the post-getter history through the call and next. The returned iterator object is reused, with a fresh done result each time.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmPromiseReaction
open Objects
open Values (Datum Text)
open GeneratorMeta (V World key num str flag fn hidden link functionProto objectProto)
open PromiseSurface (ctor proto speciesKey access prototypeObject)

namespace GetV

inductive Event where
  | box (id : ObjectId) (n : V)
  | getter (fresh : ObjectId) (receiver : V)
  | method (id : ObjectId) (receiver : V)
  | next (receiver : V)

abbrev Store := Heap (List Event)
def emptyIterator := 27
def nextMethod := 28
def getter := 29
def numberPrototype := 30
def base : Object := {prototype := some objectProto}
def fields : Properties.Fields := {getter := some (some getter),configurable := some true}
def numberObject := base.put All.iterator (.accessor (some getter) none false true)
def iteratorObject : Object := {prototype := some objectProto, properties := [(key "next",.fresh (.object nextMethod))]}
def ready : Store :=
  ⟨initial.heap.nodes ++ [iteratorObject, fn functionProto "next" 0,
    fn functionProto "get" 0,numberObject],[]⟩

theorem defined :
    Properties.Applied base All.iterator fields numberObject ∧
    ready.node numberPrototype = some numberObject ∧ ready.node emptyIterator = some iteratorObject ∧
    numberObject.own All.iterator = some (.accessor (some getter) none false true) :=
  ⟨Properties.define_iff.mp rfl,rfl,rfl,rfl⟩

def realm : Boxing.Realm (List Event) :=
  ⟨objectProto,(fun | .primitive (.number _) => some numberPrototype | _ => none),
    fun es i v => .box i v :: es⟩

def save (h : Store) (e : Event) : Store := {h with extra := e :: h.extra}

def methodBody := fn functionProto "" 0
def enter (h : Store) (v : V) :=
  let (f,t) := h.allocate methodBody
  (f,save t (.getter f v))

def calls : Calls (List Event) := fun id v args h =>
  if id = getter ∧ args = [] then
    let (f,t) := enter h v
    (.normal (.object f),t)
  else (.typeError,h)

def live (h : Store) (id : ObjectId) :=
  match h.extra with
  | .getter f _ :: _ => Nat.beq f id
  | _ => false

def ops : Invocation.Operations (List Event) :=
  ⟨realm,fun h i k v => Objects.get calls h i k v 2,live,
    fun h i v args => if args = [] then
      some (.normal (.object emptyIterator),save h (.method i v)) else none⟩

def box (h : Store) (x : V) :=
  let (i,t) := h.allocate {prototype := some numberPrototype}
  (i, save t (.box i x))

def afterGet (h : Store) (v : V) := enter (box h v).2 v
def afterCall (h : Store) (v : V) :=
  let out := afterGet h v
  save out.2 (.method out.1 v)

def yielded : Object := {prototype := some objectProto,properties := [(key "done",.fresh (flag true))]}

def pull (h : Store) := (save h (.next (.object emptyIterator))).allocate yielded

structure Visit (h : Store) (n : Nat) (i : ObjectId) (z : Store) : Prop where
  boxed : Lineage.coerce realm h (num n) = some (.normal (box h (num n)).1,(box h (num n)).2)
  selected : Invocation.Retrieved ops h (num n) All.iterator
    (.normal (.object (afterGet h (num n)).1),(afterGet h (num n)).2)
  entered : Invocation.Invoked ops h (num n) All.iterator []
    (.normal (.object emptyIterator),afterCall h (num n))
  readNext : Get calls (afterCall h (num n)) emptyIterator (key "next") (.object emptyIterator) 1
    (.normal (.object nextMethod),afterCall h (num n))
  moved : pull (afterCall h (num n)) = (i,z)
  done : Get calls z i (key "done") (.object i) 1 (.normal (flag true),z)
  exactTrace : z.extra = .next (.object emptyIterator) ::
    .method (afterGet h (num n)).1 (num n) :: .getter (afterGet h (num n)).1 (num n) ::
      .box (box h (num n)).1 (num n) :: h.extra
  fresh : h.node i = none

def visit (h : Store) (n : Nat) := pull (afterCall h (num n))

theorem untouched (h : Store) (n : Nat) {i o} (old : h.node i = some o) :
    (visit h n).2.node i = some o :=
  Heap.allocate_preserves
    (Heap.allocate_preserves (Heap.allocate_preserves old {prototype := some numberPrototype})
      methodBody) yielded


theorem visited (h : Store) (n : Nat) (boxProto : h.node numberPrototype = some numberObject)
    (record : h.node emptyIterator = some iteratorObject) :
    Visit h n (visit h n).1 (visit h n).2 := by
  let v := num n
  let b := box h v
  let g := afterGet h v
  let w := afterCall h v
  have bound : Lineage.coerce realm h v = some (.normal b.1,b.2) := rfl
  let wrapper : Object := {prototype := some numberPrototype}
  have head : b.2.node b.1 = some wrapper := h.node_allocate _
  have parent : b.2.node numberPrototype = some numberObject :=
    Heap.allocate_preserves boxProto wrapper
  have found : Get calls b.2 b.1 All.iterator v 2 (.normal (.object g.1),g.2) :=
    ⟨_,.parent head rfl rfl (.own parent defined.2.2.2),.getter⟩
  have retrieved : Invocation.Retrieved ops h v All.iterator (.normal (.object g.1),g.2) :=
    .property bound (get_iff.mp found)
  have active : ops.callable g.2 g.1 = true := Nat.beq_refl _
  have step : Invocation.Invoked ops h v All.iterator [] (.normal (.object emptyIterator),w) :=
    .method retrieved (.called active rfl)
  have iter : w.node emptyIterator = some iteratorObject :=
    Heap.allocate_preserves (Heap.allocate_preserves record wrapper) methodBody
  have moved : (visit h n).2.node (visit h n).1 = some yielded :=
    (save w (.next (.object emptyIterator))).node_allocate _
  refine ⟨bound,retrieved,step,⟨_,.own (d := .fresh (.object nextMethod)) iter rfl,.data⟩,rfl,
    ⟨_,.own (d := .fresh (flag true)) moved rfl,.data⟩,rfl,?_⟩
  · cases old : h.node (visit h n).1 with
    | none => rfl
    | some o =>
      have kept : w.node (visit h n).1 = some o :=
        Heap.allocate_preserves (Heap.allocate_preserves old wrapper) methodBody
      have fresh : w.node (visit h n).1 = none := w.allocate_fresh yielded
      rw [fresh] at kept
      cases kept

end GetV

end JsProof.Test262.SmPromiseReaction
