import Test262FunctionNew
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.FunctionNew.Tests

def accepted (mode : Mode) (src : String) : Bool :=
  match lex src with
  | .ok ts => match read mode ts with
    | some task => check task
    | none => false
  | .error _ => false

def fallbackBody (expect : String) :=
  "function __FACTORY(){};__FACTORY.prototype=17;" ++
  "if(typeof __FACTORY.prototype!==\"" ++ expect ++ "\")" ++
  "{throw new Test262Error('kind'+(typeof __FACTORY.prototype));}" ++
  "var __device=new __FACTORY();" ++
  "if(!(Object.prototype.isPrototypeOf(__device))){throw new Test262Error('chain');}"

def propertyBody (writable : String) :=
  "var desc=Object.getOwnPropertyDescriptor(Object.prototype,'constructor');" ++
  "var getFunc=function(){return 100;}; var data='data';" ++
  "var setFunc=function(value){data=value;};" ++
  "Object.defineProperty(Object.prototype,'constructor',{get:getFunc,set:setFunc,configurable:true});" ++
  "var fun=function(){};assert.sameValue(typeof fun.prototype.constructor,'function');" ++
  "verifyProperty(fun.prototype,'constructor',{writable:" ++ writable ++
  ",enumerable:false,configurable:true,});assert.sameValue(data,'data','data');"

theorem numeric : accepted .plain (fallbackBody "number") = true := by kernel_rfl
theorem accessor : accepted .properties (propertyBody "true") = true := by kernel_rfl

theorem wrong_type : accepted .plain (fallbackBody "Object") = false := by kernel_rfl
theorem wrong_writable : accepted .properties (propertyBody "false") = false := by kernel_rfl
theorem extra : accepted .plain (fallbackBody "number" ++ "void 0;") = false := by kernel_rfl
theorem helper_required : accepted .plain (propertyBody "true") = false := by kernel_rfl
theorem no_plain : accepted .properties (fallbackBody "number") = false := by kernel_rfl

theorem arity_reversed : check (.arity 3 0) = false := by kernel_rfl
theorem incorrect_tag :
    check (.prototype 100 (GeneratorMeta.ascii "[object Function]") (requested .prototype)
      (GeneratorMeta.ascii "data")) = false := by kernel_rfl
theorem wrong_restore :
    check (.prototype 100 (GeneratorMeta.ascii "[object Object]") ⟨true,false,true⟩
      (GeneratorMeta.ascii "data")) = false := by kernel_rfl

theorem throw_line : accepted .plain
    "var __func=function(){};if(__func.prototype===undefined){throw/*\n*/new Test262Error('x');}" =
    false := by kernel_rfl

theorem tiny_fuel :
    Base.construct deny noop 0 5 0 (prepared "tiny") = none := by kernel_rfl

theorem primitive_symbol (i k) :
    Base.result i (.symbol k) = .object i := rfl

theorem one_more (i j) :
    Base.result i (.object j) = .object j := rfl


end JsProof.Test262.FunctionNew.Tests

#print axioms JsProof.Test262.FunctionNew.Base.Body
#print axioms JsProof.Test262.FunctionNew.Base.choose
#print axioms JsProof.Test262.FunctionNew.Base.fresh
#print axioms JsProof.Test262.FunctionNew.Base.result
#print axioms JsProof.Test262.FunctionNew.Base.resume
#print axioms JsProof.Test262.FunctionNew.Base.construct
#print axioms JsProof.Test262.FunctionNew.Base.Constructed
#print axioms JsProof.Test262.FunctionNew.Base.construct_iff
#print axioms JsProof.Test262.FunctionNew.Base.Constructed.deterministic
#print axioms JsProof.Test262.FunctionNew.Base.getter_fault
#print axioms JsProof.Test262.FunctionNew.Base.entered_at
#print axioms JsProof.Test262.FunctionNew.Base.returned_object
#print axioms JsProof.Test262.FunctionNew.Base.returned_primitive
#print axioms JsProof.Test262.FunctionNew.Base.body_fault
#print axioms JsProof.Test262.FunctionNew.Base.discharge
#print axioms JsProof.Test262.FunctionNew.Base.returned
#print axioms JsProof.Test262.FunctionNew.Base.returned_iff
#print axioms JsProof.Test262.FunctionNew.ordinaryPrototype
#print axioms JsProof.Test262.FunctionNew.ordinaryFunction
#print axioms JsProof.Test262.FunctionNew.ordinary
#print axioms JsProof.Test262.FunctionNew.pair
#print axioms JsProof.Test262.FunctionNew.metadata
#print axioms JsProof.Test262.FunctionNew.root
#print axioms JsProof.Test262.FunctionNew.functionParent
#print axioms JsProof.Test262.FunctionNew.base
#print axioms JsProof.Test262.FunctionNew.Store
#print axioms JsProof.Test262.FunctionNew.start
#print axioms JsProof.Test262.FunctionNew.prepared
#print axioms JsProof.Test262.FunctionNew.deny
#print axioms JsProof.Test262.FunctionNew.noop
#print axioms JsProof.Test262.FunctionNew.created_shape
#print axioms JsProof.Test262.FunctionNew.created_pair
#print axioms JsProof.Test262.FunctionNew.Form
#print axioms JsProof.Test262.FunctionNew.dataAt
#print axioms JsProof.Test262.FunctionNew.proto
#print axioms JsProof.Test262.FunctionNew.typed
#print axioms JsProof.Test262.FunctionNew.factory
#print axioms JsProof.Test262.FunctionNew.linked
#print axioms JsProof.Test262.FunctionNew.born
#print axioms JsProof.Test262.FunctionNew.type_written
#print axioms JsProof.Test262.FunctionNew.order
#print axioms JsProof.Test262.FunctionNew.use_function
#print axioms JsProof.Test262.FunctionNew.requireCall
#print axioms JsProof.Test262.FunctionNew.not_callable
#print axioms JsProof.Test262.FunctionNew.replaced
#print axioms JsProof.Test262.FunctionNew.fromRoot
#print axioms JsProof.Test262.FunctionNew.non_object
#print axioms JsProof.Test262.FunctionNew.shapeLiteral
#print axioms JsProof.Test262.FunctionNew.shapeFactory
#print axioms JsProof.Test262.FunctionNew.device
#print axioms JsProof.Test262.FunctionNew.printShape
#print axioms JsProof.Test262.FunctionNew.use_method
#print axioms JsProof.Test262.FunctionNew.Accessor.Where
#print axioms JsProof.Test262.FunctionNew.Accessor.State
#print axioms JsProof.Test262.FunctionNew.Accessor.Memory
#print axioms JsProof.Test262.FunctionNew.Accessor.withBoth
#print axioms JsProof.Test262.FunctionNew.Accessor.Where.intrinsic
#print axioms JsProof.Test262.FunctionNew.Accessor.Where.whereKey
#print axioms JsProof.Test262.FunctionNew.Accessor.Where.target
#print axioms JsProof.Test262.FunctionNew.Accessor.Where.field
#print axioms JsProof.Test262.FunctionNew.Accessor.Where.deletable
#print axioms JsProof.Test262.FunctionNew.Accessor.Where.old
#print axioms JsProof.Test262.FunctionNew.Accessor.interceptor
#print axioms JsProof.Test262.FunctionNew.Accessor.fields
#print axioms JsProof.Test262.FunctionNew.Accessor.install
#print axioms JsProof.Test262.FunctionNew.Accessor.ready
#print axioms JsProof.Test262.FunctionNew.Accessor.expect
#print axioms JsProof.Test262.FunctionNew.Accessor.afterProbe
#print axioms JsProof.Test262.FunctionNew.Accessor.final
#print axioms JsProof.Test262.FunctionNew.Accessor.own
#print axioms JsProof.Test262.FunctionNew.Accessor.before
#print axioms JsProof.Test262.FunctionNew.Accessor.installs
#print axioms JsProof.Test262.FunctionNew.Accessor.shadow
#print axioms JsProof.Test262.FunctionNew.Accessor.probe
#print axioms JsProof.Test262.FunctionNew.Accessor.cleanup
#print axioms JsProof.Test262.FunctionNew.Accessor.data
#print axioms JsProof.Test262.FunctionNew.Mode
#print axioms JsProof.Test262.FunctionNew.Form.localName
#print axioms JsProof.Test262.FunctionNew.Request
#print axioms JsProof.Test262.FunctionNew.requested
#print axioms JsProof.Test262.FunctionNew.Program
#print axioms JsProof.Test262.FunctionNew.Program.mode
#print axioms JsProof.Test262.FunctionNew.string
#print axioms JsProof.Test262.FunctionNew.Reading
#print axioms JsProof.Test262.FunctionNew.Request.asReading
#print axioms JsProof.Test262.FunctionNew.Program.actual
#print axioms JsProof.Test262.FunctionNew.Program.required
#print axioms JsProof.Test262.FunctionNew.check
#print axioms JsProof.Test262.FunctionNew.Probed
#print axioms JsProof.Test262.FunctionNew.probed
#print axioms JsProof.Test262.FunctionNew.Inherited
#print axioms JsProof.Test262.FunctionNew.Created
#print axioms JsProof.Test262.FunctionNew.Program.steps
#print axioms JsProof.Test262.FunctionNew.steps
#print axioms JsProof.Test262.FunctionNew.Observed
#print axioms JsProof.Test262.FunctionNew.check_iff
#print axioms JsProof.Test262.FunctionNew.unique_count
#print axioms JsProof.Test262.FunctionNew.Run.spawn
#print axioms JsProof.Test262.FunctionNew.Run.inheritFrom
#print axioms JsProof.Test262.FunctionNew.Run.typeName
#print axioms JsProof.Test262.FunctionNew.Run.attr
#print axioms JsProof.Test262.FunctionNew.Run.preparedProbe
#print axioms JsProof.Test262.FunctionNew.Run.present
#print axioms JsProof.Test262.FunctionNew.Run.execute
#print axioms JsProof.Test262.FunctionNew.Run.outputs
#print axioms JsProof.Test262.FunctionNew.Run.equivalent
#print axioms JsProof.Test262.FunctionNew.lex
#print axioms JsProof.Test262.FunctionNew.Read.Reader
#print axioms JsProof.Test262.FunctionNew.Read.L
#print axioms JsProof.Test262.FunctionNew.Read.lit
#print axioms JsProof.Test262.FunctionNew.Read.dot
#print axioms JsProof.Test262.FunctionNew.Read.failure
#print axioms JsProof.Test262.FunctionNew.Read.guardEnd
#print axioms JsProof.Test262.FunctionNew.Read.rejectIf
#print axioms JsProof.Test262.FunctionNew.Read.checkChain
#print axioms JsProof.Test262.FunctionNew.Read.empty
#print axioms JsProof.Test262.FunctionNew.Read.declare
#print axioms JsProof.Test262.FunctionNew.Read.allocation
#print axioms JsProof.Test262.FunctionNew.Read.inherited
#print axioms JsProof.Test262.FunctionNew.Read.fallback
#print axioms JsProof.Test262.FunctionNew.Read.method
#print axioms JsProof.Test262.FunctionNew.Read.created
#print axioms JsProof.Test262.FunctionNew.Read.lengthGuard
#print axioms JsProof.Test262.FunctionNew.Read.arity
#print axioms JsProof.Test262.FunctionNew.Read.metadata
#print axioms JsProof.Test262.FunctionNew.Read.lineage
#print axioms JsProof.Test262.FunctionNew.Read.plain
#print axioms JsProof.Test262.FunctionNew.Read.accessors
#print axioms JsProof.Test262.FunctionNew.Read.verify
#print axioms JsProof.Test262.FunctionNew.Read.sameText
#print axioms JsProof.Test262.FunctionNew.Read.ctor
#print axioms JsProof.Test262.FunctionNew.Read.proto
#print axioms JsProof.Test262.FunctionNew.Read.grammar
#print axioms JsProof.Test262.FunctionNew.read
#print axioms JsProof.Test262.FunctionNew.exact_source
#print axioms JsProof.Test262.FunctionNew.Pass
#print axioms JsProof.Test262.FunctionNew.pass_both
#print axioms JsProof.Test262.FunctionNew.replay
#print axioms JsProof.Test262.FunctionNew.Pass.result
#print axioms JsProof.Test262.FunctionNew.Tests.numeric
#print axioms JsProof.Test262.FunctionNew.Tests.accessor
#print axioms JsProof.Test262.FunctionNew.Tests.wrong_type
#print axioms JsProof.Test262.FunctionNew.Tests.wrong_writable
#print axioms JsProof.Test262.FunctionNew.Tests.extra
#print axioms JsProof.Test262.FunctionNew.Tests.helper_required
#print axioms JsProof.Test262.FunctionNew.Tests.no_plain
#print axioms JsProof.Test262.FunctionNew.Tests.arity_reversed
#print axioms JsProof.Test262.FunctionNew.Tests.incorrect_tag
#print axioms JsProof.Test262.FunctionNew.Tests.wrong_restore
#print axioms JsProof.Test262.FunctionNew.Tests.throw_line
#print axioms JsProof.Test262.FunctionNew.Tests.tiny_fuel
#print axioms JsProof.Test262.FunctionNew.Tests.primitive_symbol
#print axioms JsProof.Test262.FunctionNew.Tests.one_more
