import ObjectRegExpRejected
import Test262RegExpMatchNative
import ObjectLineage

/-! A pristine Script realm. Project only the properties used to
resolve the entered constructors, the error prototype and the
effective instanceof or assert.throws observation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpInvalid
open Objects
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpMatch (Lookup Resolved resolve resolved)
open StringScripts (World proto)

def ops := RegExpMatch.nativeOps {} 0 none
def errorCtor := RegExpMatch.initial.heap.nodes.length
def errorPrototype := errorCtor+1
def syntaxCtor := errorCtor+2
def syntaxPrototype := errorCtor+3

def constructor (parent prototype : ObjectId) :=
  proto parent [(key "prototype",.data (.object prototype) false false false)]

def origin (parent ctor : ObjectId) :=
  proto parent [(key "constructor",BoxedBrand.link ctor)]

def initial : World :=
  let h := RegExpMatch.initial.heap
  let root := (h.node globalId).getD {}
  let global := (root.put (key "SyntaxError") (BoxedBrand.link syntaxCtor)).put
    (key "Test262Error") (BoxedBrand.link 5)
  let a := ((h.setNode globalId global).allocate (constructor functionPrototype errorPrototype)).2
  let b := (a.allocate (origin 0 errorCtor)).2
  let c := (b.allocate (constructor errorCtor syntaxPrototype)).2
  (c.allocate (origin errorPrototype syntaxCtor)).2

def syntaxName : Lookup := ⟨globalId,key "SyntaxError",.object syntaxCtor⟩
def harnessName : Lookup := ⟨globalId,key "Test262Error",.object 5⟩
def regexpName : Lookup := ⟨globalId,key "RegExp",.object ops.ctor⟩
def syntaxPath := [syntaxName,⟨syntaxCtor,key "prototype",.object syntaxPrototype⟩]

def pending := (initial.allocate (RegExpConstructor.raw ops.proto)).2
def raised := pending.allocate (RegExpFault.fault syntaxPrototype)
def inherited : Lookup := ⟨raised.1,key "constructor",.object syntaxCtor⟩

theorem installed : syntaxName.Read initial ∧ harnessName.Read initial ∧ regexpName.Read initial ∧
    Get ops.getter initial ops.ctor RegExpConstructor.protoKey (.object ops.ctor) ops.fuel
      (.normal (.object ops.proto),initial) :=
  ⟨Lookup.read rfl,Lookup.read rfl,Lookup.read rfl,get_iff.mpr rfl⟩

theorem observed :
    Resolved raised.2 syntaxPath ∧ Reach raised.2 raised.1 syntaxPrototype ∧
    inherited.Read raised.2 :=
  ⟨resolved rfl,(Lineage.contains_iff (h:=raised.2) (i:=raised.1)
    (j:=syntaxPrototype) (b:=true) rfl).mp rfl,Lookup.read rfl⟩

end JsProof.Test262.RegExpInvalid
