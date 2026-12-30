import Test262TargetSuperClass

/-!
Async method definitions own ordinary method properties. Each function inherits from the projected %AsyncFunction.prototype%, which inherits from %Function.prototype%. The Promise prototype and its constructor and then method are distinct objects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncClassSuper
open JsProof.Objects
open GeneratorMeta (V key num hidden fn)
open FunctionNew (Store deny)
open TargetSuper (fresh origin proto constructor)
open TopLevel (varProperty)
open CallTarget (global root initial read)
open JsProof.Values (Text)

def basePromise : Object :=
  {prototype := some 0,properties := [hidden "constructor" (.object 8) true,hidden "then" (.object 9) true]}
def promiseCtor := fn 1 "Promise" 1 [GeneratorMeta.link 7 false]
def method := key "method"
def routine := fn 6 "method" 0
def promise : Object := {prototype := some 7}
def ordinary (p : ObjectId) := FunctionNew.Base.fresh 0 (.object p)
def entry (v : ObjectId) := Descriptor.data (.object v) true false true
def realm := root.put (key "Promise") (.data (.object 8) true false true)
def begin : Store :=
  let t := ((initial.setNode global realm).allocate {prototype := some 1}).2
  let t := (t.allocate basePromise).2
  let t := (t.allocate promiseCtor).2
  (t.allocate (fn 1 "then" 2)).2
def reserved (name : String) := realm.put (key name) (varProperty .undef)
def prepare (name : String) := begin.setNode global (reserved name)
def layout (binding name : String) := fresh origin name 0 (prepare binding)
def baseProto := (proto (some 0) 11).put method (entry 12)
def parent (binding name : String) : Store :=
  ((layout binding name).allocate routine).2.setNode 10 baseProto

def first (strict : Bool) (v name : String) :=
  GlobalVar.Introduced global strict begin (key v) (prepare v) ∧
  (layout v name).node 10 = some (proto (some 0) 11) ∧
  (layout v name).node 11 = some (constructor name 0 1 10) ∧
  Properties.Applied (proto (some 0) 11) method
    {value := some (.object 12),writable := some true,enumerable := some false,
      configurable := some true} baseProto ∧
  (parent v name).node 12 = some routine ∧
  TargetSuper.extendsFrom (parent v name) 11 10

theorem first_done (strict : Bool) :
    first strict "child" "A" ∧ first strict "p" "Foo" :=
  ⟨⟨GlobalVar.introduced rfl _,rfl,rfl,Properties.define_iff.mp rfl,rfl,TargetSuper.heritage rfl⟩,
   ⟨GlobalVar.introduced rfl _,rfl,rfl,Properties.define_iff.mp rfl,rfl,TargetSuper.heritage rfl⟩⟩

def direct := parent "p" "Foo"
def object := (direct.allocate (ordinary 10)).2
def returned := (object.allocate promise).2
def p := key "p"
def saved := returned.setNode global ((reserved "p").put p (varProperty (.object 14)))
def native : GeneratorMeta.World :=
  {helpers := .plain,heap := saved,slots := [(8,.ctor),(12,.method),(13,.plain),(14,.plain)]}
def frame (method self : ObjectId) := CallTarget.call global true method (.explicit self) []

def Direct (strict : Bool) :=
  first strict "p" "Foo" ∧
  (∃ e, TargetSuper.lexically strict (reserved "p") [("Foo",11)] = some e ∧
    e.read (.script strict) (key "Foo") = some (.object 11)) ∧
  FunctionNew.Base.Constructed deny FunctionNew.noop 0 11 direct.nodes.length direct
    (.normal (.object 13),object) ∧
  Get deny object 13 method (.object 13) 2 (.normal (.object 12),object) ∧
  (frame 12 13).receiver = some (.object 13) ∧
  CallTarget.getNewTarget [some (frame 12 13)] = some .undef ∧
  object.node 14 = none ∧ returned.node 14 = some promise ∧
  GlobalVar.Placed global deny strict returned p (.object 14) saved ∧
  read saved p (.object 14) ∧ read saved (key "Promise") (.object 8) ∧
  Get deny saved 8 (key "prototype") (.object 8) 1 (.normal (.object 7),saved) ∧
  native.instanceTest (.object 14) 8 = some true

theorem direct_done (strict : Bool) : Direct strict :=
  ⟨(first_done strict).2,⟨_,rfl,rfl⟩,FunctionNew.Base.construct_iff.mp rfl,
    get_iff.mpr rfl,rfl,rfl,rfl,rfl,GlobalVar.placed _ rfl _,get_iff.mpr rfl,
    get_iff.mpr rfl,get_iff.mpr rfl,rfl⟩

end JsProof.Test262.AsyncClassSuper
