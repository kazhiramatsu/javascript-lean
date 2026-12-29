import ObjectIteratorProposalOpen
import Test262IteratorProposalSurface
import Test262ArraySyntax
import Test262CompoundNumbers

/-! A literal with an inherited proposal method, poisonous next getter
and a return hook. Each hook checks this and the empty argument list.
The heap records observable writes even when the hook throws. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorProposalValidation
open Values Objects
open GeneratorMeta (key V guarded)
open IteratorProposal (Method)
open IteratorTrace (root)
open IteratorPlan (iterProto staticRead static_get hidden)
open IteratorShape (ordinaryFunction)
open Keyed.Constructor (nextKey)
open Assignment.Closing (returnKey)
open Iteration.Proposal (Request Fault)

inductive Argument where
  | constant (x : ArrayScripts.Constant)
  | maximumPlus (n : Nat)
  deriving Repr, Lean.ToExpr

def Argument.eval : Argument → Option V
  | .constant c => some (.primitive c.value)
  | .maximumPlus n => do
    let sum ← Compound.ArithmeticNumber.sum (.ofNat ArraySearch.limit) (.ofNat n)
    return .primitive (.number sum)

theorem offsets :
    Argument.eval (.maximumPlus 1) = some (.primitive (.number (.ofNat 9007199254740992))) ∧
    Argument.eval (.maximumPlus 3) = some (.primitive (.number (.ofNat 9007199254740994))) := by
  decide +kernel

def request : Method → V → V → Request
  | .includes,a,b => .includes a b
  | .chunks,a,_ => .chunks a
  | .windows,a,b => .windows a b

inductive Hook where
  | method | getter
  deriving Repr, Lean.ToExpr

structure Cell where
  closed : Bool := false
  gets : Nat := 0
  next : Nat := 0
  invalid : Bool := false
  deriving Repr

abbrev Memory := Heap Cell

def rangeId := IteratorProposal.initial.nodes.length
def rangeProto := rangeId + 1
def harnessProto := rangeId + 2
def nextId := rangeId + 3
def returnId := rangeId + 4
def owner := rangeId + 5

def source (kind : Hook) : Object :=
  let close := match kind with
    | .method => Descriptor.data (.object returnId) true true true
    | .getter => Descriptor.accessor (some returnId) none true true
  {prototype := some iterProto, properties :=
    [(nextKey,.accessor (some nextId) none true true),(returnKey,close)]}

def initial (kind : Hook) : Memory :=
  let ctor := IteratorPlan.ctorObject rangeProto (some IteratorShape.functionProto)
  let proto : Object := {prototype := some root,properties := [(key "constructor",hidden rangeId)]}
  let error : Object := {prototype := some root}
  ⟨IteratorProposal.initial.nodes ++
    [ctor,proto,error,ordinaryFunction,ordinaryFunction,source kind],{}⟩

def raise (h : Memory) : V × Memory :=
  let fresh := h.allocate {prototype := some rangeProto}
  (.object fresh.1,fresh.2)

theorem range_fresh (h : Memory) : ∃ i t, raise h = (.object i,t) ∧
    h.node i = none ∧ t.node i = some {prototype := some rangeProto} :=
  ⟨_,_,rfl,h.allocate_fresh _,h.node_allocate _⟩

def poison (h : Memory) : Outcome Cell V :=
  let fresh := h.allocate {prototype := some harnessProto}
  (.throwValue (.object fresh.1),fresh.2)

def call (kind : Hook) : Calls Cell := fun fn self args h =>
  if self = .object owner ∧ args = [] then
    if fn = nextId then poison {h with extra := {h.extra with next := h.extra.next+1}}
    else if fn = returnId then
      match kind with
      | .getter => poison {h with extra := {h.extra with gets := h.extra.gets+1}}
      | .method =>
        let fresh := h.allocate {prototype := some root}
        (.normal (.object fresh.1),{fresh.2 with extra := {h.extra with closed := true}})
    else (.typeError,{h with extra := {h.extra with invalid := true}})
  else (.typeError,{h with extra := {h.extra with invalid := true}})

def context (kind : Hook) : Iteration.Guard.Context Cell :=
  ⟨⟨call kind,fun _ i => i == returnId || i == nextId⟩,0,fun _ => none,raise⟩

theorem accessible (kind : Hook) (m : Method) :
    Get (call kind) (initial kind) owner (key m.name) (.object owner)
      (initial kind).nodes.length (.normal (.object m.id),initial kind) :=
  by cases kind <;> cases m <;> exact static_get rfl _

theorem close_marks (h : Memory) :
    (call .method returnId (.object owner) [] h).2.extra.closed = true := rfl

theorem close_counts (h : Memory) :
    (call .getter returnId (.object owner) [] h).2.extra.gets = h.extra.gets + 1 := rfl

end JsProof.Test262.IteratorProposalValidation
