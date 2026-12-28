import Test262RegExpAttributes
import ObjectDefineProperties

/-! A fresh function declaration with no formal parameters and an
empty body. Construction reads the ordinary prototype, allocates
the instance and retains that receiver for the implicit undefined
return. The assertion reads the constructor from the thrown object. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpFlagError
open Objects
open PrimitiveHome (key)
open RegExpIterator (globalId symbolId functionPrototype)
open RegExpMatch (Lookup Resolved resolve resolved)
open StringScripts (World State proto)
open RegExpAttributes (objectId)

def defineId := RegExpAttributes.initial.heap.nodes.length
def ctor := defineId + 1
def prototype := ctor + 1
def custom := proto functionPrototype
    [(key "prototype",.data (.object prototype) true false false)]
def origin := proto 0 [(key "constructor",BoxedBrand.link ctor)]

def initial : World :=
  let h := RegExpAttributes.initial.heap
  let obj := ((h.node objectId).getD {}).put (key "defineProperties") (BoxedBrand.link defineId)
  let symbols := ((h.node symbolId).getD {}).put (key "toPrimitive")
    (.data (.symbol Symbols.Constant.toPrimitive.id) false false false)
  let t := (h.setNode objectId obj).setNode symbolId symbols
  let u := (t.allocate (proto functionPrototype)).2
  ((u.allocate custom).2.allocate origin).2

def definitions : List Lookup :=
  [⟨globalId,key "Object",.object objectId⟩,⟨objectId,key "defineProperties",.object defineId⟩]

def primitive := RegExpMatch.symbol "toPrimitive" Symbols.Constant.toPrimitive.id

theorem installed :
    Resolved initial definitions ∧ Resolved initial primitive ∧
    initial.node ctor = some custom ∧ initial.node prototype = some origin :=
  ⟨resolved rfl,resolved rfl,rfl,rfl⟩

abbrev Reply := Outcome State Objects.Value

def raise (h : World) : Reply :=
  match StringMutation.read h ctor (key "prototype") with
  | some (.object p,t) =>
    let (i,u) := t.allocate (proto p)
    (.throwValue (.object i),u)
  | _ => RegExpClosures.unsupported h

def Constructed (h : World) (i : ObjectId) (t : World) :=
  ∃ p, Get StringScripts.getter h ctor (key "prototype") (.object ctor) 3
      (.normal (.object p),h) ∧
    h.allocate (proto p) = (i,t) ∧ h.node i = none ∧ t.node i = some (proto p)

theorem raised (hit : raise h = (.throwValue (.object i),t)) : Constructed h i t := by
  unfold raise at hit
  split at hit
  next p u found =>
    have unchanged := RegExpExecReuse.preserved found
    subst u
    cases hit
    exact ⟨p,StringMutation.read_iff.mp found,rfl,h.allocate_fresh (proto p),h.node_allocate (proto p)⟩
  next => cases hit

inductive Target where
  | custom | harness
  deriving Lean.ToExpr

def Target.fn : Target → ObjectId
  | .custom => ctor
  | .harness => 5

def received (target : Target) (i : ObjectId) : Lookup :=
  ⟨i,key "constructor",.object target.fn⟩

theorem distinct : Target.custom.fn ≠ Target.harness.fn := by decide

end JsProof.Test262.RegExpFlagError
