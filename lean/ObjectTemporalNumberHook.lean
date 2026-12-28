import ObjectExoticPrimitive
import ObjectTemporalPayload

/-!
A numeric observer has two accessors. On the number path the first
getter allocates a fresh function, which must be called with the
observer as this and no arguments. Its result is a primitive Number.
The auxiliary log is local to this conversion. The original heap and
payloads are projected back after the allocation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Temporal.NumberHook
open Values (Text Number)
open Objects.Conversion

inductive Event where
  | read (label : Text)
  | call (label : Text)
  deriving DecidableEq, Repr, Lean.ToExpr

abbrev Log := List Event

structure Hook where
  proto : ObjectId
  symbol : SymbolId
  getter : ObjectId
  fallback : ObjectId
  receiver : ObjectId
  label : Text
  result : Number

def observer (q : Hook) : Object where
  prototype := some q.proto
  properties := [(valueOfKey,.accessor (some q.getter) none true true),
    (toStringKey,.accessor (some q.fallback) none true true)]

def listen (w : World S) (log : Log) : Heap Log := ⟨w.heap.nodes,log⟩

def expected (q : Hook) (h : Heap Log) : Heap Log :=
  { (h.allocate {}).2 with extra := h.extra ++ [.read q.label] }

def done (q : Hook) (h : Heap Log) : Heap Log :=
  {expected q h with extra := (h.extra ++ [.read q.label]) ++ [.call q.label]}

def accessor (q : Hook) : Calls Log := fun id this args h =>
  if id = q.getter ∧ this = .object q.receiver ∧ args = [] then
    (.normal (.object h.nodes.length),expected q h)
  else (.typeError,h)

def ops (q : Hook) (fn : ObjectId) : Operations Log where
  get h base k := Objects.get (accessor q) h base k (.object base) 2
  callable _ method := decide (method = .object fn)
  call h method this args :=
    if method = .object fn ∧ this = .object q.receiver ∧ args = [] then
      some (.normal (.primitive (.number q.result)),{h with extra := h.extra ++ [.call q.label]})
    else none

variable {S : Type} {q : Hook} {w t : World S}

structure Ready (q : Hook) (w : World S) : Prop where
  object : w.heap.node q.receiver = some (observer q)
  base : ∃ parent, w.heap.node q.proto = some parent ∧ parent.prototype = none ∧
    parent.own (.symbol q.symbol) = none

theorem Ready.preserved (h : Ready q w) (e : w.extendsHeap t) : Ready q t := by
  obtain ⟨parent,base,no,absent⟩ := h.base
  exact ⟨(e.2 _ _ h.object).1,parent,(e.2 _ _ base).1,no,absent⟩

theorem exoticMissing (h : Ready q w) (log : Log) :
    Get (accessor q) (listen w log) q.receiver (.symbol q.symbol) (.object q.receiver) 2
      (.normal .undef,listen w log) := by
  obtain ⟨parent,base,no,absent⟩ := h.base
  have node : (listen w log).node q.receiver = some (observer q) := h.object
  exact ⟨_,Search.parent node rfl rfl (.missing base absent no),.absent⟩

theorem accessed (h : Ready q w) (log : Log) :
    Get (accessor q) (listen w log) q.receiver valueOfKey (.object q.receiver) 2
      (.normal (.object w.heap.nodes.length),expected q (listen w log)) := by
  have node : (listen w log).node q.receiver = some (observer q) := h.object
  refine ⟨some ⟨q.receiver,.accessor (some q.getter) none true true⟩,.own node rfl,?_⟩
  have read := Read.getter (call := accessor q) (h := listen w log) (this := .object q.receiver)
    (g := q.getter) (s := none) (e := true) (c := true)
  rw [accessor,ite_eq_left ⟨rfl,rfl,rfl⟩] at read
  exact read

end JsProof.Objects.Temporal.NumberHook
