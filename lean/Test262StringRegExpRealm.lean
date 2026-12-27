import Test262StringSearch
import ObjectDefineProperty

/-! ECMA-262 (2025) §§7.2.6, 13.2.7.3, 22.2.3.1–3 and 22.2.6.8.
A flagless dot literal has a valid pattern, a matcher slot, an inherited
@@match method, and a writable own lastIndex initially set to +0.
The grammar never executes that matcher. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringRegExp
open Objects
open StringScripts (State World matchKey proto getter)
open PrimitiveHome (key)

def protoId : ObjectId := 23
def matcher : ObjectId := 24
def regexpPrototype : Object := proto 0 [(matchKey,BoxedBrand.link matcher)]

def firstHeap : World :=
  ((StringScripts.initial.allocate regexpPrototype).2.allocate {}).2

theorem initial_prototype : firstHeap.node protoId = some regexpPrototype :=
  Heap.allocate_preserves (StringScripts.initial.node_allocate regexpPrototype) {}

inductive Literal where
  | ordinary | dot
  deriving Repr, Lean.ToExpr

def Literal.node : Literal → Object
  | .ordinary => proto 0
  | .dot => proto protoId [(key "lastIndex",.data (.primitive (.number .posZero)) true false false)]

theorem dot_own : Literal.dot.node.own matchKey = none ∧
    Literal.dot.node.own (key "lastIndex") =
      some (.data (.primitive (.number .posZero)) true false false) := ⟨rfl,rfl⟩

structure Realm where
  heap : World
  slots : List ObjectId

def initial : Realm := ⟨firstHeap,[]⟩

def create (r : Realm) (source : Literal) : ObjectId × Realm :=
  let (i,t) := r.heap.allocate source.node
  let slots := match source with | .ordinary => r.slots | .dot => i :: r.slots
  (i,⟨t,slots⟩)

theorem fresh (r : Realm) (source : Literal) :
    r.heap.node (create r source).1 = none ∧
    (create r source).2.heap.node (create r source).1 = some source.node :=
  ⟨r.heap.allocate_fresh source.node,r.heap.node_allocate source.node⟩

def brand (slots : List ObjectId) (_ : World) (i : ObjectId) := slots.contains i

def ops (slots : List ObjectId) : Strings.Ops State :=
  {StringScripts.operations with isRegExp := StringScripts.isRegExp (brand slots)}

theorem created (r : Realm) :
    brand (create r .dot).2.slots (create r .dot).2.heap (create r .dot).1 = true := by
  change (r.heap.nodes.length :: r.slots).contains r.heap.nodes.length = true
  rw [List.contains_cons,show (r.heap.nodes.length == r.heap.nodes.length) = true from
    decide_eq_true rfl];rfl

theorem inherited {h : World} (own : h.node i = some Literal.dot.node)
    (base : h.node protoId = some regexpPrototype) :
    Get getter h i matchKey (.object i) 3 (.normal (.object matcher),h) :=
  ⟨some ⟨protoId,BoxedBrand.link matcher⟩,
    .parent own dot_own.1 rfl (.own base rfl),.data⟩

theorem inherited_positive {h : World} (own : h.node i = some Literal.dot.node)
    (base : h.node protoId = some regexpPrototype) (slots : List ObjectId) :
    (ops slots).isRegExp h (.object i) = some (.normal true,h) :=
  StringScripts.match_present (brand slots) (inherited own base) (fun bad => by cases bad)

theorem uses_brand {h : World} (read : Get getter h i matchKey (.object i) 3 (.normal .undef,h))
    (slots : List ObjectId) :
    (ops slots).isRegExp h (.object i) = some (.normal (slots.contains i),h) := by
  change StringScripts.isRegExp (brand slots) h (.object i) = _
  rw [StringScripts.isRegExp,StringScripts.lookup_iff.mpr read]
  rfl

end JsProof.Test262.StringRegExp
