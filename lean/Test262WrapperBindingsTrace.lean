import Test262WrapperBindingsArgument

set_option backward.match.sparseCases false
namespace JsProof.Test262.WrapperBindings
open Objects
open Values (Datum Text)
open BoxedBrand (World State Reads)
open WrapperInheritance (Wrapper Made initial home constructor create pristine)

inductive Query where
  | tag (ty : Text)
  | parent
  | samePrototype
  | value (answer : Datum)
  deriving Repr, Lean.ToExpr

structure Command where
  name : String
  wrapper : Wrapper
  arg : Argument
  observation : Query
  deriving Repr, Lean.ToExpr

def Command.stored (c : Command) := Argument.data c.wrapper c.arg

def Query.check (d : Datum) : Query → Bool
  | .tag ty => decide (ty = Assignments.ascii "object")
  | .parent | .samePrototype => true
  | .value answer => Harness.same d answer

def Command.check (c : Command) :=
  Argument.allowed c.wrapper c.arg && Query.check c.stored c.observation

abbrev Env := List (String × ObjectId)

def lookup (x : String) : Env → Option ObjectId
  | [] => none
  | (name,i)::rest => if name = x then some i else lookup x rest

theorem latest (x : String) (i : ObjectId) (e : Env) :
    lookup x ((x,i)::e) = some i := by rw [lookup,ite_eq_left rfl]

theorem other {x y : String} (different : y ≠ x) (i : ObjectId) (e : Env) :
    lookup x ((y,i)::e) = lookup x e := by rw [lookup,ite_eq_right different]

def Backlink (w : Wrapper) (t : World) (i : ObjectId) :=
  Reads t i "constructor" w.ctor 2 ∧ Reads t w.ctor "prototype" w.proto ∧
  t.node w.proto = some (home w)

def Seen (c : Command) (t : World) (e : Env) (i : ObjectId) : Prop :=
  lookup c.name e = some i ∧ match c.observation with
  | .tag ty => Backlink c.wrapper t i ∧ ty = Assignments.ascii "object"
  | .samePrototype => Backlink c.wrapper t i
  | .parent => Reads t c.wrapper.ctor "prototype" c.wrapper.proto ∧
    ∀ r : Boxing.Realm State, Lineage.isPrototypeOf r t (.object c.wrapper.proto)
      (.object i) = some (.normal true,t)
  | .value answer =>
    Reads t i "valueOf" c.wrapper.method.id 2 ∧
    BoxedBrand.invoke c.wrapper.method t.extra.slots (.object i) [] =
      .normal (.primitive answer)

theorem backlink {h t : World} {w : Wrapper} {d : Datum} {i : ObjectId}
    (endpoints : Ready t) (made : Made h w d i t) : Backlink w t i := by
  have proto := endpoints _ _ (pristine w).protoNode
  have ctor := endpoints _ _ (pristine w).ctorNode
  exact ⟨(WrapperInheritance.inheritance made proto rfl).1,
    fun _ => ⟨_,.own (d := .data (.object w.proto) false false false) ctor rfl,.data⟩,proto⟩

theorem seen {c : Command} {h t : World} {i : ObjectId} (e : Env)
    (endpoints : Ready t) (made : Made h c.wrapper c.stored i t)
    (ok : Query.check c.stored c.observation = true) :
    Seen c t ((c.name,i)::e) i := by
  refine ⟨latest _ _ _,?_⟩
  have back := backlink endpoints made
  cases q : c.observation <;> rw [q] at ok
  · exact ⟨back,of_decide_eq_true ok⟩
  · exact ⟨back.2.1,direct_link made⟩
  · exact back
  · rw [← (Harness.same_iff ..).mp ok]
    exact WrapperInheritance.observed made back.2.2

end JsProof.Test262.WrapperBindings
