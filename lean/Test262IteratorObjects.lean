import ObjectIteratorResult
import Test262ProtocolSymbol

/-! Common projected objects for String and RegExp String iterators.
The object representing a suspended generator inherits next. It has
its own internal slots, which cannot be inherited through a prototype. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorObjects
open Objects
open PrimitiveHome (key)
open StringScripts (proto)
open BoxedBrand (link)

inductive Kind where
  | string
  | regexp
  deriving Repr, Lean.ToExpr, DecidableEq

def Kind.tag : Kind → String
  | .string => "String Iterator"
  | .regexp => "RegExp String Iterator"

def tagKey := Key.symbol Symbols.Constant.toStringTag.id
def iteratorKey := Key.symbol Symbols.Constant.iterator.id
def nextKey := key "next"

def Kind.prototype (kind : Kind) (base fn : ObjectId) :=
  proto base [(nextKey,link fn),
    (tagKey,.data (.primitive (.text (Assignments.ascii kind.tag))) false false true)]

def method (func : ObjectId) := proto func
  [(Assign.lengthKey,.data (.primitive (.number .posZero)) false false true),
   (key "name",.data (.primitive (.text (Assignments.ascii "next"))) false false true)]

def accepts (id : ObjectId) (r : Objects.Value) := decide (r = .object id)

theorem accepts_iff {id : ObjectId} : accepts id r = true ↔ r = .object id := decide_eq_true_iff

theorem child_unbranded {id : ObjectId} {S : Type} {h : Heap S} (present : h.node id = some o) :
    accepts id (.object (h.allocate (proto id)).1) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have eq := Objects.Value.object.inj (accepts_iff.mp ok)
  have fresh := h.allocate_fresh (proto id)
  rw [eq,present] at fresh
  cases fresh

theorem primitive_unbranded (id : ObjectId) (d : Values.Datum) :
    accepts id (.primitive d) = false := rfl

theorem symbol_unbranded (id : ObjectId) (s : SymbolId) :
    accepts id (.symbol s) = false := rfl

end JsProof.Test262.IteratorObjects
