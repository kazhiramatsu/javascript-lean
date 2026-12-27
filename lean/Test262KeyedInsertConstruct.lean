import Test262KeyedInsertMetadata

/-!
Reflect.construct rejects these methods as newTarget. A direct new
expression first evaluates the member and all arguments, then fails
the constructor test. Callback bodies never run on this path.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedInsert
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Insert (Owner)
open KeyedTable (Brand Leaf Base State)
open ObjectBox (World)

inductive Argument where
  | leaf (v : Leaf)
  | arrow (d : Datum)
  deriving Repr, Lean.ToExpr

def evaluate (s : State) : Argument → Option (V × State)
  | .leaf e => KeyedTable.value s e
  | .arrow _ => some (KeyedTable.make s (ObjectBox.functionObject 0))

inductive ListExpr where
  | empty
  | pair (k : Leaf) (a : Argument)
  deriving Repr, Lean.ToExpr

def arguments (s : State) : ListExpr → Option (List V × State)
  | .empty => some ([],s)
  | .pair k a => do
    let (item,t) ← KeyedTable.value s k
    let (value,z) ← evaluate t a
    return ([item,value],z)

def Arguments (s : State) (vs : List V) (z : State) : ListExpr → Prop
  | .empty => vs = [] ∧ z = s
  | .pair k a => ∃ item t v, KeyedTable.value s k = some (item,t) ∧
      evaluate t a = some (v,z) ∧ vs = [item,v]

def newMethod (a : Site) (answer : Bool) (args : ListExpr) : Option Unit := do
  KeyedTable.verifyRead realm (KeyedTable.ctor a.owner.kind) (key "prototype") (.object a.proto)
  KeyedTable.verifyRead realm a.proto a.property (.object a.id)
  guard (decide (Constructors.isConstructor a.capability = answer))
  let (.object i,t) ← KeyedTable.construct initial (.direct a.owner.kind) .omit | none
  KeyedTable.verifyRead t.heap i a.property (.object a.id)
  let (_,_) ← arguments t args
  guard (!Constructors.isConstructor a.capability)

def NewMethod (a : Site) (answer : Bool) (args : ListExpr) :=
  ClassBoxed.Data realm (KeyedTable.ctor a.owner.kind) (key "prototype") (.object a.proto) ∧
  ClassBoxed.Data realm a.proto a.property (.object a.id) ∧
  Constructors.HelperReturns a.capability answer ∧
  ∃ i t vs z, KeyedTable.Constructed initial (.direct a.owner.kind) .omit (.object i) t ∧
    ClassBoxed.Data t.heap i a.property (.object a.id) ∧ Arguments t vs z args ∧
    ¬ Constructors.Constructible a.capability

theorem arguments_sound {s args vs z} (ok : arguments s args = some (vs,z)) :
    Arguments s vs z args := by
  cases args with
  | empty => cases ok;exact ⟨rfl,rfl⟩
  | pair =>
    obtain ⟨⟨_,_⟩,item,more⟩ := unpack ok
    obtain ⟨⟨_,_⟩,value,done⟩ := unpack more
    cases done
    exact ⟨_,_,_,item,value,rfl⟩

theorem construct_sound {a answer args} (ok : newMethod a answer args = some ()) :
    NewMethod a answer args := by
  obtain ⟨⟨⟩,proto,more⟩ := unpack ok
  obtain ⟨⟨⟩,method,more⟩ := unpack more
  obtain ⟨_,claim,more⟩ := unpack more
  obtain ⟨⟨v,_⟩,made,tail⟩ := unpack more
  cases v <;> try cases tail
  obtain ⟨⟨⟩,actual,tail⟩ := unpack tail
  obtain ⟨⟨_,_⟩,arguments,_⟩ := unpack tail
  have no : false = answer := of_decide_eq_true (guarded claim)
  cases no
  exact ⟨KeyedTable.verify_iff.mp proto,KeyedTable.verify_iff.mp method,helper_false a,
    _,_,_,_,KeyedTable.construct_iff.mp made,KeyedTable.verify_iff.mp actual,
    arguments_sound arguments,non_constructor a⟩
end JsProof.Test262.KeyedInsert
