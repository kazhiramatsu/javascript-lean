import Test262ClassForbiddenMethod
import Test262GeneratorMetaExceptions
import ObjectForInExact

/-!
An ordinary projection for strict functions and bound wrappers. ECMA-262 edition 16 sections 10.2.4 and 17.1 prescribe inherited throwing accessors and prohibit own caller and arguments. The standard shares one thrower. The operational results below do not assume any equality between accessor identities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionAccess
open Objects (Object Heap ObjectId Descriptor Key)
open GeneratorMeta (V num flag key str fn link hidden)
open Classes.Restricted (RestrictedKey)
abbrev Field := RestrictedKey

def property (k : Field) := key k.text

/-- Four possible primitive identifiers are enough for every aliasing
pattern of the four observed accessor slots. -/
inductive Thrower where
  | first | second | third | fourth

def Thrower.id : Thrower → ObjectId
  | .first => 2
  | .second => 3
  | .third => 4
  | .fourth => 5

structure Layout where
  getter : Field → Thrower
  setter : Field → Thrower

def standard : Layout := ⟨fun _ => .first,fun _ => .first⟩

def separate : Layout :=
  ⟨fun k => match k with | .caller => .first | .arguments => .second,
    fun k => match k with | .caller => .third | .arguments => .fourth⟩

def poison (a : Layout) (k : Field) : Descriptor :=
  .accessor (some (a.getter k).id) (some (a.setter k).id) false true

def parent (a : Layout) : Object :=
  {prototype := some 0,properties := [
    (property .caller,poison a .caller), (property .arguments,poison a .arguments)]}

inductive Subject where
  | ordinary (name : String)
  | bound
  deriving Lean.ToExpr

def target : Object := fn 1 "target" 0 [link 7 true]

def boundWrapper (o : Object) (name : String) (arity supplied : Nat) : Object :=
  {prototype := o.prototype,properties := GeneratorMeta.metadata ("bound " ++ name) (arity - supplied)}

def active : Subject → Object
  | .ordinary name => fn 1 name 0 [link 7 true]
  | .bound => boundWrapper target "target" 0 0

def constructor : Subject → ObjectId
  | .ordinary _ => 6
  | .bound => 8

def prototype (f : Subject) : Object :=
  {prototype := some 0,properties := [hidden "constructor" (.object (constructor f)) true]}

def additional : Subject → Object
  | .ordinary _ => {prototype := some 7}
  | .bound => target

abbrev Log := List (ObjectId × V × List V)
abbrev Store := Heap Log

def thrower : Object := {prototype := some 1,extensible := false}
def plain : Object := {prototype := some 0}

/-- 0 Object.prototype, 1 Function.prototype, 2..5 reserved throwers,
6 inspected function, 7 prototype for the ordinary target, 8 a receiver
or bound target, 9 captured this, 10 and 11 the two fresh write values.
Only fields observable in this grammar are projected. -/
def realm (a : Layout) (f : Subject) (log : Log := []) : Store :=
  ⟨[{},parent a,thrower,thrower,thrower,thrower,active f,prototype f,additional f,plain,plain,plain],log⟩

def invoke : Objects.Calls Log := fun id receiver args s =>
  (.typeError,{s with extra := s.extra ++ [(id,receiver,args)]})

def receiver : V := .object 6

theorem shared (k : Field) :
    poison standard k = .accessor (some 2) (some 2) false true := rfl

theorem split_layout (k : Field) : (separate.getter k).id ≠ (separate.setter k).id := by
  cases k <;> decide

theorem absence (f : Subject) (k : Field) :
    (active f).own (property k) = none ∧ (active f).prototype = some 1 := by
  cases f <;> cases k <;> exact ⟨rfl,rfl⟩

theorem inherited (a : Layout) (k : Field) :
    (parent a).own (property k) = some (poison a k) ∧
    (poison a k).enumerable = false ∧ (poison a k).configurable = true := by
  cases k <;> exact ⟨rfl,rfl,rfl⟩

theorem callable_shape (name : String) :
    (active (.ordinary name)).own (key "prototype") = some (.data (.object 7) true false false) ∧
    (prototype (.ordinary name)).own (key "constructor") = some (.data receiver true false true) ∧
    (active (.ordinary name)).own (key "name") = some (.data (str name) false false true) :=
  ⟨rfl,rfl,rfl⟩

theorem binding :
    (active .bound).prototype = target.prototype ∧
    (active .bound).own (key "prototype") = none ∧
    (active .bound).own (key "name") = some (.data (str "bound target") false false true) ∧
    (active .bound).own (key "length") = some (.data (num 0) false false true) :=
  ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.FunctionAccess
