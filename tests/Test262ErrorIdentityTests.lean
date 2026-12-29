import Test262ErrorIdentity
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ErrorIdentity.Tests

open JsProof.Values


def inspect (mode : Profile) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect .base "assert.sameValue( Error.isError( 0n ), false );assert.sameValue( Error.isError( BigInt(42) ), false );assert.sameValue( Error.isError( -0 ), false );assert.sameValue( Error.isError( Symbol() ), false );" = some true := by kernel_rfl
example : inspect .base "assert.sameValue(Error.isError.name,\"isError\");" = some true := by kernel_rfl
example : inspect .ctor "assert.sameValue(isConstructor(Error.isError),false,\"ctor check\");assert.throws(TypeError,function(){new Error.isError();});" = some true := by kernel_rfl
example : inspect .base "var fakeError={__proto__:Error.prototype, constructor:Error,message:\"\",stack:new Error().stack};if(typeof Symbol===\"function\"&&typeof Symbol.toStringTag===\"symbol\"){fakeError[Symbol.toStringTag]=\"Error\";}assert.sameValue( Error.isError( fakeError ), false );" = some true := by kernel_rfl
example : inspect .base "/*synthetic*/assert.sameValue( Error.isError( new Error() ), true ); assert.sameValue( Error.isError( new EvalError() ), true ); assert.sameValue( Error.isError( new RangeError() ), true ); assert.sameValue( Error.isError( new ReferenceError() ), true ); assert.sameValue( Error.isError( new SyntaxError() ), true ); assert.sameValue( Error.isError( new TypeError() ), true ); assert.sameValue( Error.isError( new URIError() ), true ); if(typeof AggregateError!==\"undefined\"){assert.sameValue( Error.isError( new AggregateError([]) ), true );} if(typeof SuppressedError!==\"undefined\"){assert.sameValue( Error.isError( new SuppressedError() ), true );}" = some true := by kernel_rfl
example : inspect .cross "/*synthetic*/var other=$262.createRealm().global; assert.sameValue( Error.isError( new other.Error() ), true ); assert.sameValue( Error.isError( new other.EvalError() ), true ); assert.sameValue( Error.isError( new other.RangeError() ), true ); assert.sameValue( Error.isError( new other.ReferenceError() ), true ); assert.sameValue( Error.isError( new other.SyntaxError() ), true ); assert.sameValue( Error.isError( new other.TypeError() ), true ); assert.sameValue( Error.isError( new other.URIError() ), true ); if(typeof AggregateError!==\"undefined\"){assert.sameValue( Error.isError( new other.AggregateError([]) ), true );} if(typeof SuppressedError!==\"undefined\"){assert.sameValue( Error.isError( new other.SuppressedError() ), true );}" = some true := by kernel_rfl
example : inspect .dynamic "/*synthetic*/var other=$262.createRealm().global; assert.sameValue( Error.isError( new other.Object() ), false ); assert.sameValue( Error.isError( new other.Array() ), false ); assert.sameValue( Error.isError( new other.Function(\"\") ), false ); assert.sameValue( Error.isError( new other.RegExp(\"a\") ), false );assert.sameValue( Error.isError( other.Error ), false ); assert.sameValue( Error.isError( other.EvalError ), false ); assert.sameValue( Error.isError( other.RangeError ), false ); assert.sameValue( Error.isError( other.ReferenceError ), false ); assert.sameValue( Error.isError( other.SyntaxError ), false ); assert.sameValue( Error.isError( other.TypeError ), false ); assert.sameValue( Error.isError( other.URIError ), false ); if(typeof other.AggregateError!==\"undefined\"){assert.sameValue( Error.isError( other.AggregateError ), false );} if(typeof other.SuppressedError!==\"undefined\"){assert.sameValue( Error.isError( other.SuppressedError ), false );}" = some true := by kernel_rfl
example : inspect .base "/*synthetic*/assert.sameValue( Error.isError( {} ), false ); assert.sameValue( Error.isError( [] ), false ); assert.sameValue( Error.isError( function(){} ), false ); assert.sameValue( Error.isError( /a/g ), false );assert.sameValue( Error.isError( Error ), false ); assert.sameValue( Error.isError( EvalError ), false ); assert.sameValue( Error.isError( RangeError ), false ); assert.sameValue( Error.isError( ReferenceError ), false ); assert.sameValue( Error.isError( SyntaxError ), false ); assert.sameValue( Error.isError( TypeError ), false ); assert.sameValue( Error.isError( URIError ), false ); if(typeof AggregateError!==\"undefined\"){assert.sameValue( Error.isError( AggregateError ), false );} if(typeof SuppressedError!==\"undefined\"){assert.sameValue( Error.isError( SuppressedError ), false );}" = some true := by kernel_rfl
example : inspect .base "/*synthetic*/class MyError extends Error{} class MyEvalError extends EvalError{} class MyRangeError extends RangeError{} class MyReferenceError extends ReferenceError{} class MySyntaxError extends SyntaxError{} class MyTypeError extends TypeError{} class MyURIError extends URIError{}assert.sameValue( Error.isError( new MyError() ), true ); assert.sameValue( Error.isError( new MyEvalError() ), true ); assert.sameValue( Error.isError( new MyRangeError() ), true ); assert.sameValue( Error.isError( new MyReferenceError() ), true ); assert.sameValue( Error.isError( new MySyntaxError() ), true ); assert.sameValue( Error.isError( new MyTypeError() ), true ); assert.sameValue( Error.isError( new MyURIError() ), true ); if(typeof AggregateError!==\"undefined\"){class MyAggregateError extends AggregateError{}assert.sameValue( Error.isError( new MyAggregateError([]) ), true );} if(typeof SuppressedError!==\"undefined\"){class MySuppressedError extends SuppressedError{}assert.sameValue( Error.isError( new MySuppressedError() ), true );}" = some true := by kernel_rfl
example : inspect .base "assert.sameValue( Error.isError(  ), false );assert.sameValue( Error.isError( true ), false );assert.sameValue( Error.isError( null ), false );assert.sameValue( Error.isError( NaN ), false );assert.sameValue( Error.isError( -Infinity ), false );assert.sameValue( Error.isError( undefined ), false );" = some true := by kernel_rfl
example : inspect .base "assert.sameValue( Error.isError( 1 ), true );" = some false := by kernel_rfl
example : inspect .base "assert.sameValue( Error.isError( 0nname ), false );" = none := by kernel_rfl
example : inspect .base "assert.sameValue( Error.isError( 0 n ), false );" = none := by kernel_rfl
example : inspect .base "assert.sameValue(Error.isError.name,\"error\");" = some false := by kernel_rfl
example : inspect .base "assert.sameValue(isConstructor(Error.isError),false,\"ctor check\");assert.throws(TypeError,function(){new Error.isError();});" = some false := by kernel_rfl
example : inspect .ctor "assert.sameValue(isConstructor(Error.isError),true,\"ctor check\");assert.throws(TypeError,function(){new Error.isError();});" = some false := by kernel_rfl
example : inspect .base "var fakeError={__proto__:Error.prototype, constructor:Error,message:\"\",stack:new Error().stack};if(typeof Symbol===\"function\"&&typeof Symbol.toStringTag===\"symbol\"){fakeError[Symbol.toStringTag]=\"Test\";}assert.sameValue( Error.isError( fakeError ), false );" = none := by kernel_rfl
example : inspect .base "var fakeError={__proto__:Error.prototype, constructor:Error,message:\"\",stack:new Error().stack};if(typeof Symbol===\"function\"&&typeof Symbol.toStringTag===\"symbol\"){fakeError[Symbol.toStringTag]=\"Error\";}assert.sameValue( Error.isError( fakeError ), true );" = some false := by kernel_rfl
example : inspect .cross "/*synthetic*/var other=$262.createRealm().global; assert.sameValue( Error.isError( new other.Object() ), false ); assert.sameValue( Error.isError( new other.Array() ), false ); assert.sameValue( Error.isError( new other.Function(\"\") ), false ); assert.sameValue( Error.isError( new other.RegExp(\"a\") ), false );assert.sameValue( Error.isError( other.Error ), false ); assert.sameValue( Error.isError( other.EvalError ), false ); assert.sameValue( Error.isError( other.RangeError ), false ); assert.sameValue( Error.isError( other.ReferenceError ), false ); assert.sameValue( Error.isError( other.SyntaxError ), false ); assert.sameValue( Error.isError( other.TypeError ), false ); assert.sameValue( Error.isError( other.URIError ), false ); if(typeof other.AggregateError!==\"undefined\"){assert.sameValue( Error.isError( other.AggregateError ), false );} if(typeof other.SuppressedError!==\"undefined\"){assert.sameValue( Error.isError( other.SuppressedError ), false );}" = some false := by kernel_rfl
example : inspect .dynamic "/*synthetic*/var other=$262.createRealm().global; assert.sameValue( Error.isError( new other.Object() ), false ); assert.sameValue( Error.isError( new other.Array() ), false ); assert.sameValue( Error.isError( new other.Function(\"throw 1\") ), false ); assert.sameValue( Error.isError( new other.RegExp(\"a\") ), false );assert.sameValue( Error.isError( other.Error ), false ); assert.sameValue( Error.isError( other.EvalError ), false ); assert.sameValue( Error.isError( other.RangeError ), false ); assert.sameValue( Error.isError( other.ReferenceError ), false ); assert.sameValue( Error.isError( other.SyntaxError ), false ); assert.sameValue( Error.isError( other.TypeError ), false ); assert.sameValue( Error.isError( other.URIError ), false ); if(typeof other.AggregateError!==\"undefined\"){assert.sameValue( Error.isError( other.AggregateError ), false );} if(typeof other.SuppressedError!==\"undefined\"){assert.sameValue( Error.isError( other.SuppressedError ), false );}" = none := by kernel_rfl
example : inspect .base "/*synthetic*/class MyError extends Fake{} class MyEvalError extends EvalError{} class MyRangeError extends RangeError{} class MyReferenceError extends ReferenceError{} class MySyntaxError extends SyntaxError{} class MyTypeError extends TypeError{} class MyURIError extends URIError{}assert.sameValue( Error.isError( new MyError() ), true ); assert.sameValue( Error.isError( new MyEvalError() ), true ); assert.sameValue( Error.isError( new MyRangeError() ), true ); assert.sameValue( Error.isError( new MyReferenceError() ), true ); assert.sameValue( Error.isError( new MySyntaxError() ), true ); assert.sameValue( Error.isError( new MyTypeError() ), true ); assert.sameValue( Error.isError( new MyURIError() ), true ); if(typeof AggregateError!==\"undefined\"){class MyAggregateError extends AggregateError{}assert.sameValue( Error.isError( new MyAggregateError([]) ), true );} if(typeof SuppressedError!==\"undefined\"){class MySuppressedError extends SuppressedError{}assert.sameValue( Error.isError( new MySuppressedError() ), true );}" = none := by kernel_rfl
example : inspect .base "/*synthetic*/assert.sameValue( Error.isError( new Error() ), false ); assert.sameValue( Error.isError( new EvalError() ), true ); assert.sameValue( Error.isError( new RangeError() ), true ); assert.sameValue( Error.isError( new ReferenceError() ), true ); assert.sameValue( Error.isError( new SyntaxError() ), true ); assert.sameValue( Error.isError( new TypeError() ), true ); assert.sameValue( Error.isError( new URIError() ), true ); if(typeof AggregateError!==\"undefined\"){assert.sameValue( Error.isError( new AggregateError([]) ), true );} if(typeof SuppressedError!==\"undefined\"){assert.sameValue( Error.isError( new SuppressedError() ), true );}" = some false := by kernel_rfl
example : inspect .base "/*synthetic*/assert.sameValue( Error.isError( new Error() ), true ); assert.sameValue( Error.isError( new EvalError() ), true ); assert.sameValue( Error.isError( new RangeError() ), true ); assert.sameValue( Error.isError( new ReferenceError() ), true ); assert.sameValue( Error.isError( new SyntaxError() ), true ); assert.sameValue( Error.isError( new TypeError() ), true ); assert.sameValue( Error.isError( new URIError() ), true ); if(typeof AggregateError!==\"undefined\"){assert.sameValue( Error.isError( new AggregateError() ), true );} if(typeof SuppressedError!==\"undefined\"){assert.sameValue( Error.isError( new SuppressedError() ), true );}" = none := by kernel_rfl
example : inspect .base "/*synthetic*/assert.sameValue( Error.isError( {} ), false ); assert.sameValue( Error.isError( [] ), false ); assert.sameValue( Error.isError( function(){} ), false ); assert.sameValue( Error.isError( /a/gi ), false );assert.sameValue( Error.isError( Error ), false ); assert.sameValue( Error.isError( EvalError ), false ); assert.sameValue( Error.isError( RangeError ), false ); assert.sameValue( Error.isError( ReferenceError ), false ); assert.sameValue( Error.isError( SyntaxError ), false ); assert.sameValue( Error.isError( TypeError ), false ); assert.sameValue( Error.isError( URIError ), false ); if(typeof AggregateError!==\"undefined\"){assert.sameValue( Error.isError( AggregateError ), false );} if(typeof SuppressedError!==\"undefined\"){assert.sameValue( Error.isError( SuppressedError ), false );}" = none := by kernel_rfl
example : inspect .cross "/*synthetic*/assert.sameValue( Error.isError( new Error() ), true ); assert.sameValue( Error.isError( new EvalError() ), true ); assert.sameValue( Error.isError( new RangeError() ), true ); assert.sameValue( Error.isError( new ReferenceError() ), true ); assert.sameValue( Error.isError( new SyntaxError() ), true ); assert.sameValue( Error.isError( new TypeError() ), true ); assert.sameValue( Error.isError( new URIError() ), true ); if(typeof AggregateError!==\"undefined\"){assert.sameValue( Error.isError( new AggregateError([]) ), true );} if(typeof SuppressedError!==\"undefined\"){assert.sameValue( Error.isError( new SuppressedError() ), true );}" = some false := by kernel_rfl

end JsProof.Test262.ErrorIdentity.Tests

#print axioms JsProof.Test262.ErrorIdentity.V
#print axioms JsProof.Test262.ErrorIdentity.Store
#print axioms JsProof.Test262.ErrorIdentity.isError
#print axioms JsProof.Test262.ErrorIdentity.Branded
#print axioms JsProof.Test262.ErrorIdentity.owns_iff
#print axioms JsProof.Test262.ErrorIdentity.isError_iff
#print axioms JsProof.Test262.ErrorIdentity.tag_slot
#print axioms JsProof.Test262.ErrorIdentity.ignores_properties
#print axioms JsProof.Test262.ErrorIdentity.Live
#print axioms JsProof.Test262.ErrorIdentity.place
#print axioms JsProof.Test262.ErrorIdentity.place_id
#print axioms JsProof.Test262.ErrorIdentity.place_node
#print axioms JsProof.Test262.ErrorIdentity.place_preserves
#print axioms JsProof.Test262.ErrorIdentity.Live.next
#print axioms JsProof.Test262.ErrorIdentity.Live.fresh
#print axioms JsProof.Test262.ErrorIdentity.old_brand
#print axioms JsProof.Test262.ErrorIdentity.copied_object
#print axioms JsProof.Test262.ErrorIdentity.Kind
#print axioms JsProof.Test262.ErrorIdentity.Kind.name
#print axioms JsProof.Test262.ErrorIdentity.Kind.read
#print axioms JsProof.Test262.ErrorIdentity.standard
#print axioms JsProof.Test262.ErrorIdentity.kinds
#print axioms JsProof.Test262.ErrorIdentity.Target
#print axioms JsProof.Test262.ErrorIdentity.Target.offset
#print axioms JsProof.Test262.ErrorIdentity.Kind.index
#print axioms JsProof.Test262.ErrorIdentity.Target.ctor
#print axioms JsProof.Test262.ErrorIdentity.Target.proto
#print axioms JsProof.Test262.ErrorIdentity.Target.functionRoot
#print axioms JsProof.Test262.ErrorIdentity.Target.objectRoot
#print axioms JsProof.Test262.ErrorIdentity.Target.parent
#print axioms JsProof.Test262.ErrorIdentity.Target.parentProto
#print axioms JsProof.Test262.ErrorIdentity.prototypeKey
#print axioms JsProof.Test262.ErrorIdentity.constructorKey
#print axioms JsProof.Test262.ErrorIdentity.Target.functionObject
#print axioms JsProof.Test262.ErrorIdentity.Target.prototypeObject
#print axioms JsProof.Test262.ErrorIdentity.Target.nodes
#print axioms JsProof.Test262.ErrorIdentity.seed
#print axioms JsProof.Test262.ErrorIdentity.linked
#print axioms JsProof.Test262.ErrorIdentity.disjoint
#print axioms JsProof.Test262.ErrorIdentity.Ready
#print axioms JsProof.Test262.ErrorIdentity.ready
#print axioms JsProof.Test262.ErrorIdentity.Ready.placed
#print axioms JsProof.Test262.ErrorIdentity.Ready.proto
#print axioms JsProof.Test262.ErrorIdentity.Ready.super
#print axioms JsProof.Test262.ErrorIdentity.arrayProto
#print axioms JsProof.Test262.ErrorIdentity.emptyList
#print axioms JsProof.Test262.ErrorIdentity.before
#print axioms JsProof.Test262.ErrorIdentity.error
#print axioms JsProof.Test262.ErrorIdentity.data
#print axioms JsProof.Test262.ErrorIdentity.finalObject
#print axioms JsProof.Test262.ErrorIdentity.create
#print axioms JsProof.Test262.ErrorIdentity.Ready.before
#print axioms JsProof.Test262.ErrorIdentity.Built
#print axioms JsProof.Test262.ErrorIdentity.built
#print axioms JsProof.Test262.ErrorIdentity.aggregate_arrays
#print axioms JsProof.Test262.ErrorIdentity.Ready.create
#print axioms JsProof.Test262.ErrorIdentity.partialObject
#print axioms JsProof.Test262.ErrorIdentity.unfinished
#print axioms JsProof.Test262.ErrorIdentity.fakeId
#print axioms JsProof.Test262.ErrorIdentity.sample
#print axioms JsProof.Test262.ErrorIdentity.stackKey
#print axioms JsProof.Test262.ErrorIdentity.absent_read
#print axioms JsProof.Test262.ErrorIdentity.imitation
#print axioms JsProof.Test262.ErrorIdentity.staged
#print axioms JsProof.Test262.ErrorIdentity.asError
#print axioms JsProof.Test262.ErrorIdentity.labelled
#print axioms JsProof.Test262.ErrorIdentity.disguised
#print axioms JsProof.Test262.ErrorIdentity.copy_fails
#print axioms JsProof.Test262.ErrorIdentity.not_constructor
#print axioms JsProof.Test262.ErrorIdentity.Ordinary
#print axioms JsProof.Test262.ErrorIdentity.Ordinary.image
#print axioms JsProof.Test262.ErrorIdentity.Subject
#print axioms JsProof.Test262.ErrorIdentity.Subject.expected
#print axioms JsProof.Test262.ErrorIdentity.Subject.evaluate
#print axioms JsProof.Test262.ErrorIdentity.Subject.exact
#print axioms JsProof.Test262.ErrorIdentity.Check
#print axioms JsProof.Test262.ErrorIdentity.agrees
#print axioms JsProof.Test262.ErrorIdentity.Check.step
#print axioms JsProof.Test262.ErrorIdentity.Sequence
#print axioms JsProof.Test262.ErrorIdentity.Sequence.final
#print axioms JsProof.Test262.ErrorIdentity.agrees_iff
#print axioms JsProof.Test262.ErrorIdentity.staticFn
#print axioms JsProof.Test262.ErrorIdentity.methodRole
#print axioms JsProof.Test262.ErrorIdentity.construct
#print axioms JsProof.Test262.ErrorIdentity.Named
#print axioms JsProof.Test262.ErrorIdentity.named_iff
#print axioms JsProof.Test262.ErrorIdentity.NotConstructor
#print axioms JsProof.Test262.ErrorIdentity.ctor_iff
#print axioms JsProof.Test262.ErrorIdentity.read
#print axioms JsProof.Test262.ErrorIdentity.scan
#print axioms JsProof.Test262.ErrorIdentity.lex
#print axioms JsProof.Test262.ErrorIdentity.Profile
#print axioms JsProof.Test262.ErrorIdentity.Program
#print axioms JsProof.Test262.ErrorIdentity.Program.profile
#print axioms JsProof.Test262.ErrorIdentity.fn
#print axioms JsProof.Test262.ErrorIdentity.beginCall
#print axioms JsProof.Test262.ErrorIdentity.ending
#print axioms JsProof.Test262.ErrorIdentity.ctor
#print axioms JsProof.Test262.ErrorIdentity.named
#print axioms JsProof.Test262.ErrorIdentity.fake
#print axioms JsProof.Test262.ErrorIdentity.literal
#print axioms JsProof.Test262.ErrorIdentity.primitiveChecks
#print axioms JsProof.Test262.ErrorIdentity.realm
#print axioms JsProof.Test262.ErrorIdentity.classDecl
#print axioms JsProof.Test262.ErrorIdentity.access
#print axioms JsProof.Test262.ErrorIdentity.creation
#print axioms JsProof.Test262.ErrorIdentity.guarded
#print axioms JsProof.Test262.ErrorIdentity.familyChecks
#print axioms JsProof.Test262.ErrorIdentity.constructed
#print axioms JsProof.Test262.ErrorIdentity.plainLiteral
#print axioms JsProof.Test262.ErrorIdentity.newOther
#print axioms JsProof.Test262.ErrorIdentity.nonErrors
#print axioms JsProof.Test262.ErrorIdentity.objects
#print axioms JsProof.Test262.ErrorIdentity.parse
#print axioms JsProof.Test262.ErrorIdentity.passes
#print axioms JsProof.Test262.ErrorIdentity.Fake
#print axioms JsProof.Test262.ErrorIdentity.fake_iff
#print axioms JsProof.Test262.ErrorIdentity.Runs
#print axioms JsProof.Test262.ErrorIdentity.approved
#print axioms JsProof.Test262.ErrorIdentity.Observed
#print axioms JsProof.Test262.ErrorIdentity.passes_iff
#print axioms JsProof.Test262.ErrorIdentity.approved_iff
#print axioms JsProof.Test262.ErrorIdentity.Pass
#print axioms JsProof.Test262.ErrorIdentity.verified
#print axioms JsProof.Test262.ErrorIdentity.Pass.replay
