import Test262Constructors

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.Constructors.Tests

private def accept (source : String) (library : Library := Properties.standard) : Bool :=
  match Arrow.lexAll source with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some ss => check library ss

private def probe (p : String) :=
  "assert.sameValue(isConstructor(" ++ p ++ "),false);"

private def attempt (s : String) :=
  "assert.throws(TypeError,()=>{" ++ s ++ "});"

private def get := probe "Reflect.get"
private def direct := attempt "new Reflect.get({},'');"

theorem direct_call :
    accept (get ++ direct) = true ∧
    accept (get ++ attempt "new Reflect.get;") = true ∧
    accept (get ++ attempt "new Reflect.get();") = true :=
  ⟨rfl,rfl,rfl⟩

theorem qualified_calls :
    accept (probe "Date.prototype.getDay" ++
      attempt "let date=new Date(Date.now());new date.getDay();") = true ∧
    accept (probe "DataView.prototype.getInt16" ++
      attempt "let dv=new DataView(new ArrayBuffer(16));new dv.getInt16(0,0);") = true ∧
    accept (probe "BigInt.prototype.toString" ++ attempt "let n=1n;new n.toString();") = true :=
  ⟨rfl,rfl,rfl⟩

theorem alias :
    accept (probe "Function.prototype.call" ++ "var call=Function.prototype.call;" ++
      attempt "new call;") = true ∧
    accept (probe "Function.prototype.call" ++ "var call=Function;" ++
      attempt "new call;") = false :=
  ⟨rfl,rfl⟩

theorem explicit_paths :
    accept (get ++ attempt "new Reflect.set({},'x',1);") = true ∧
    accept (get ++ attempt "new Math.abs();") = false ∧
    accept (get ++ attempt "new Reflect.get.name();") = false ∧
    accept (get ++ attempt "new Reflect.noSuchMember();") = false ∧
    accept (probe "Reflect.other" ++ direct) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem lexical_guards :
    Arrow.prepare "()=>{'?=>=';}" = some "()? {'?=>=';}" ∧
    accept (get ++ "assert.throws(TypeError,()\n=>{new Reflect.get();});") = false ∧
    accept (get ++ "assert.throws(TypeError,()\r\n=>{new Reflect.get();});") = false ∧
    accept (get ++ "assert.throws(TypeError,()?{new Reflect.get();});") = false ∧
    accept (get ++ attempt "let date>new Date(Date.now());new date.getDay();") = false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem guarded_inputs :
    accept (get ++ attempt "new Reflect.get(unknown());") = false ∧
    accept (get ++ attempt "new Reflect.get({get x(){throw 1;}});") = false ∧
    accept (get ++ attempt "new Reflect.get(()=>{throw 1;});") = false ∧
    accept (get ++ attempt "new Reflect.get(...xs);") = false ∧
    accept (get ++ attempt "throw new TypeError();") = false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem shadowing :
    accept (get ++ attempt "let Reflect=new Map();new Reflect.get();") = false ∧
    accept (get ++ attempt "let m=new Map();new Reflect.get();") = false ∧
    accept (get ++ "var assert=Reflect.get;" ++ attempt "new assert;") = false ∧
    accept (get ++ attempt "let date=new Date(Date.now());new date.get();") = false :=
  ⟨rfl,rfl,rfl,rfl⟩

private def ambiguous (_ : String) : Properties.Table :=
  [⟨["Reflect"],"get","get",2⟩,⟨["Reflect"],"get","get",2⟩]

theorem table_guards :
    accept (get ++ direct) ambiguous = false ∧
    accept (probe "Function.prototype.constructor" ++ attempt "new Function.prototype.constructor();")
      (fun _ => [⟨["Function","prototype"],"constructor","Function",1⟩]) = false ∧
    accept (probe "Object" ++ attempt "new Object();")
      (fun _ => [⟨[],"Object","Object",1⟩]) = false :=
  ⟨rfl,rfl,rfl⟩

theorem entire_script :
    accept (get ++ direct ++ "0;") = false ∧ accept get = false ∧ accept direct = false ∧
    accept ("assert.sameValue(isConstructor(Reflect.get),true);" ++ direct) = false ∧
    accept (get ++ "assert.throws(RangeError,()=>{new Reflect.get();});") = false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem ordered_arguments :
    evaluate 5 [.object,.rawArray,.freshSymbol,.arrow,.sharedView] =
      ([.object 5,.rawArray 7 6,.symbol 8,.closure .arrow 9,.int32View 10 11],12) := rfl

end JsProof.Test262.Constructors.Tests
#print axioms JsProof.Test262.Arrow.checked
#print axioms JsProof.Test262.Arrow.lexed
#print axioms JsProof.Test262.Constructors.Argument.step
#print axioms JsProof.Test262.Constructors.evaluate_steps
#print axioms JsProof.Test262.Constructors.arguments_iff
#print axioms JsProof.Test262.Constructors.Arguments.deterministic
#print axioms JsProof.Test262.Constructors.Arguments.arity
#print axioms JsProof.Test262.Constructors.Arguments.monotone
#print axioms JsProof.Test262.Constructors.Initializer.prepares
#print axioms JsProof.Test262.Constructors.Initialized.origin
#print axioms JsProof.Test262.Constructors.resolve_iff
#print axioms JsProof.Test262.Constructors.lookup_iff
#print axioms JsProof.Test262.Constructors.Binds.member
#print axioms JsProof.Test262.Constructors.Binds.unique
#print axioms JsProof.Test262.Constructors.isConstructor_iff
#print axioms JsProof.Test262.Constructors.method_not_constructor
#print axioms JsProof.Test262.Constructors.reflect_rejects
#print axioms JsProof.Test262.Constructors.helper_false
#print axioms JsProof.Test262.Constructors.helper_exact
#print axioms JsProof.Test262.Constructors.Probe.asserts_false
#print axioms JsProof.Test262.Constructors.probe_iff
#print axioms JsProof.Test262.Constructors.Attempt.run
#print axioms JsProof.Test262.Constructors.EvaluateNew.checked
#print axioms JsProof.Test262.Constructors.EvaluateNew.result
#print axioms JsProof.Test262.Constructors.attempts_run
#print axioms JsProof.Test262.Constructors.Attempts.checked
#print axioms JsProof.Test262.Constructors.Attempts.deterministic
#print axioms JsProof.Test262.Constructors.completes_iff
#print axioms JsProof.Test262.Constructors.pass
#print axioms JsProof.Test262.Constructors.Pass.probe
#print axioms JsProof.Test262.Constructors.Tests.direct_call
#print axioms JsProof.Test262.Constructors.Tests.qualified_calls
#print axioms JsProof.Test262.Constructors.Tests.alias
#print axioms JsProof.Test262.Constructors.Tests.explicit_paths
#print axioms JsProof.Test262.Constructors.Tests.lexical_guards
#print axioms JsProof.Test262.Constructors.Tests.guarded_inputs
#print axioms JsProof.Test262.Constructors.Tests.shadowing
#print axioms JsProof.Test262.Constructors.Tests.table_guards
#print axioms JsProof.Test262.Constructors.Tests.entire_script
#print axioms JsProof.Test262.Constructors.Tests.ordered_arguments
