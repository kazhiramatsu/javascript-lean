import Test262SmTypedShellIteration
import Test262SmClassDirectDenied
import Test262IntrinsicOwnMaterialize
import ObjectTypedEntry
import ObjectApplyArguments

/-!
Concrete constructors and the pinned helper's synthetic classes both inherit from %TypedArray%. Materialize the actual descriptor returned by the legacy prototype accessor followed by Object.getOwnPropertyDescriptor. Distinguish invocation from construction of the from method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedShell
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrayStates (Layout callbackId)
open TypedArrays (Element)
open SmTypedLoop (Visits)
open Objects.Iteration
open TryCatch (World)


open GeneratorMeta (fn hidden link)
open IntrinsicOwn (Reads Fresh materialize)
def fromDescriptor := Descriptor.data (.object 12) true false true
def classParent : ClassDefinition.Parent := ⟨2,some 3⟩
def ctorPrototype (c : Ctor) :=
  (TargetSuper.proto (some 3) 10).put (key "BYTES_PER_ELEMENT")
    (.data (num c.element.bytes) false false false)
def functionObject (c : Ctor) :=
  (TargetSuper.constructor c.binding (if c.shared then 0 else 3) 2 9).put (key "BYTES_PER_ELEMENT")
    (.data (num c.element.bytes) false false false)

-- Constructor, descriptor and method lookup use one local address projection
-- for the current roster entry. No entry is compared to a previous one here.
def realm (c : Ctor) : Store :=
  ⟨[{properties:=[(key "__proto__",.accessor (some 11) (some 13) false true)]},
    fn 0 "" 0 [hidden "call" (.object 4) true,hidden "apply" (.object 5) true],
    fn 1 "TypedArray" 0 [link 3 false,(key "from",fromDescriptor)],
    {prototype:=some 0,properties:=[hidden "constructor" (.object 2) true]},
    fn 1 "call" 1,fn 1 "apply" 2,fn 1 "apply" 3,
    {prototype:=some 0,properties:=[hidden "apply" (.object 6) true]},
    Arrays.build (some 14) 0 [],ctorPrototype c,functionObject c,
    fn 1 "get __proto__" 0, fn 1 "from" 1, fn 1 "set __proto__" 1, {prototype:=some 0}],()⟩

def legacy : Calls Unit := fun method receiver args h =>
  match method,receiver,args with
  | 11,.object id,[] =>
    match h.node id with
    | some o => (.normal ((o.prototype.map Value.object).getD (.primitive .null)),h)
    | none => (.typeError,h)
  | _,_,_ => (.typeError,h)

structure Bound (c : Ctor) : Prop where
  ctor : (realm c).node 10 = some (functionObject c)
  parent : (functionObject c).prototype = some classParent.ctor
  ownProto : Reads (realm c) 10 (key "prototype") (.object 9)
  prototype : (realm c).node 9 = some (ctorPrototype c)
  shared : (ctorPrototype c).prototype = classParent.proto
  name : Reads (realm c) 10 (key "name") (str c.binding)
  arity : Reads (realm c) 10 lengthKey (num (if c.shared then 0 else 3))
  width : Reads (realm c) 10 (key "BYTES_PER_ELEMENT") (num c.element.bytes)
  widthAgain : Reads (realm c) 9 (key "BYTES_PER_ELEMENT") (num c.element.bytes)
  canonical : Reads (realm c) 9 (key "constructor") (.object 10)

theorem bound (c : Ctor) : Bound c := by
  exact ⟨rfl,rfl,fun _ => get_iff.mpr rfl,rfl,rfl,fun _ => get_iff.mpr rfl,
    fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl,
    fun _ => get_iff.mpr rfl⟩

def method : TypedArrayBrands.Entry := ⟨0,.constructor,"from",1,.from⟩
def created (c : Ctor) := ((realm c).allocate (materialize 0 fromDescriptor)).2

structure Surface (c : Ctor) : Prop where
  owner : Get legacy (realm c) 10 (key "__proto__") (.object 10) 4 (.normal (.object 2),realm c)
  descriptor : IntrinsicOwn.getOwnDescriptor (realm c) 2 0 (key "from") =
    some (.normal (.object 15),created c)
  fresh : Fresh (realm c) (created c) 0 15 fromDescriptor
  configurable : Reads (created c) 15 (key "configurable") (flag true)
  enumerable : Reads (created c) 15 (key "enumerable") (flag false)
  writable : Reads (created c) 15 (key "writable") (flag true)
  methodRead : Get deny (created c) 10 (key "from") (.object 10) 2
    (.normal (.object 12),created c)
  length : Reads (created c) 12 lengthKey (num 1)
  entry : TypedArrayBrands.resolve .constructor "from" = some method
  construction : (TypedArrayBrands.Node.method method).constructible = false
  callable : (TypedArrayBrands.Node.method method).callable = true

theorem surface (c : Ctor) : Surface c := by
  have fresh : Fresh (realm c) (created c) 0 15 fromDescriptor := IntrinsicOwn.created _ _ _
  exact ⟨get_iff.mpr rfl,rfl,fresh,fresh.read (f:=.configurable) rfl,
    fresh.read (f:=.enumerable) rfl,fresh.read (f:=.writable) rfl,get_iff.mpr rfl,
    fun _ => get_iff.mpr rfl,rfl,rfl,rfl⟩

end JsProof.Test262.SmTypedShell
