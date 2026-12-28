import Test262FunctionAlias
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.FunctionAlias.Tests

def accepted (mode : Mode) (src : String) : Bool :=
  match lex src with
  | .ok ts => match read mode ts with
    | some task => check task
    | none => false
  | .error _ => false


def decimalInput (n expected : String) :=
  "function __func(){arguments[0]['E']=" ++ n ++ ";}" ++
  "var __obj={};__func(__obj);" ++
  "if(__obj.E!==" ++ expected ++ "){throw new Test262Error('changed'+__obj.E);}"

def nested := "(function(){(function(){(function(){})()})()})()"

def constructorScript (message result expected : String) :=
  "var __FACTORY,__obj,obj;__FACTORY=function(){this.prop=7;obj={};obj.prop='z';" ++
  "obj.slot=this;return obj;};__obj=new __FACTORY();" ++
  "if(obj.prop!=='z'){throw new Test262Error('g'+obj.prop);}" ++
  "if(" ++ result ++ ".prop!=='z'){throw new Test262Error('r'+" ++ message ++ ".prop);}" ++
  "if(__obj.slot.prop!==" ++ expected ++ "){throw new Test262Error('a'+" ++ message ++ ".slot.prop);}"

theorem shared_message : accepted .both (constructorScript "obj" "__obj" "7") = true :=
  by kernel_rfl
theorem returned_message : accepted .both (constructorScript "__obj" "__obj" "7") = true :=
  by kernel_rfl
theorem unbound_message : accepted .both (constructorScript "x" "__obj" "7") = false :=
  by kernel_rfl
theorem wrong_receiver : accepted .both (constructorScript "obj" "obj" "7") = false :=
  by kernel_rfl
theorem wrong_slot : accepted .both (constructorScript "obj" "__obj" "8") = false :=
  by kernel_rfl

theorem nested_ok : accepted .both nested = true := by kernel_rfl
theorem decimal_ok : accepted .both (decimalInput "1.37" "1.37") = true := by kernel_rfl

theorem wrong_number : accepted .both (decimalInput "1.37" "1.38") = false := by kernel_rfl
theorem extra_digit : accepted .both (decimalInput "1.372" "1.372") = false := by kernel_rfl
theorem suffix : accepted .both (decimalInput "1.37e2" "1.37e2") = false := by kernel_rfl
theorem bare : accepted .both "(function(){})" = false := by kernel_rfl
theorem unclosed : accepted .both "(function(){(function(){})()" = false := by kernel_rfl
theorem leftover : accepted .both (nested ++ "()") = false := by kernel_rfl
theorem wrong_mode : accepted .sloppy nested = false := by kernel_rfl

theorem changed_text : check (.copy true .expression [65] [66] [67] [65] [66,67]) = false := by kernel_rfl
theorem outer_name : check (.expression (.parameter 8) 7) = false := by kernel_rfl
theorem unchanged : check (.expression .replacement 5) = false := by kernel_rfl
theorem implicit : execute true (.copy false .declaration [] [] [] [] []) = none := by kernel_rfl

theorem restricted_inc : accepted .sloppy
  ("function __func(arg1,arg2){arg1/*\n*/++;arg2+='z';};" ++
  "var x=1;y=2;var a='a';b='b';__func(x,a);__func(y,b);" ++
  "if(x!==1||y!==2||a!=='a'||b!=='b'){throw new Test262Error(''+x+''+y+''+a+''+b);}") =
    false := by kernel_rfl

theorem thirty_two : Nest.code 32 FunctionNew.start =
    some (.normal (some .undef),Nest.allocate 32 FunctionNew.start) :=
  Nest.complete 31 _


end JsProof.Test262.FunctionAlias.Tests

#print axioms JsProof.Test262.FunctionAlias.Tests.constructorScript
#print axioms JsProof.Test262.FunctionAlias.Tests.shared_message
#print axioms JsProof.Test262.FunctionAlias.Tests.returned_message
#print axioms JsProof.Test262.FunctionAlias.Tests.unbound_message
#print axioms JsProof.Test262.FunctionAlias.Tests.wrong_receiver
#print axioms JsProof.Test262.FunctionAlias.Tests.wrong_slot

#print axioms JsProof.Test262.FunctionAlias.Nest.allocate
#print axioms JsProof.Test262.FunctionAlias.Nest.code
#print axioms JsProof.Test262.FunctionAlias.Nest.falls_through
#print axioms JsProof.Test262.FunctionAlias.Nest.complete
#print axioms JsProof.Test262.FunctionAlias.Nest.growth
#print axioms JsProof.Test262.FunctionAlias.Nest.declared
#print axioms JsProof.Test262.FunctionAlias.ObjectArgument.Field
#print axioms JsProof.Test262.FunctionAlias.ObjectArgument.Field.name
#print axioms JsProof.Test262.FunctionAlias.ObjectArgument.Field.direct
#print axioms JsProof.Test262.FunctionAlias.ObjectArgument.Field.names
#print axioms JsProof.Test262.FunctionAlias.ObjectArgument.heap
#print axioms JsProof.Test262.FunctionAlias.ObjectArgument.same
#print axioms JsProof.Test262.FunctionAlias.ObjectArgument.points_to
#print axioms JsProof.Test262.FunctionAlias.ObjectArgument.code
#print axioms JsProof.Test262.FunctionAlias.ObjectArgument.written
#print axioms JsProof.Test262.FunctionAlias.ObjectArgument.run
#print axioms JsProof.Test262.FunctionAlias.ObjectArgument.reaches_caller
#print axioms JsProof.Test262.FunctionAlias.ObjectArgument.hundredths
#print axioms JsProof.Test262.FunctionAlias.ObjectArgument.rounded
#print axioms JsProof.Test262.FunctionAlias.ObjectArgument.Scalar
#print axioms JsProof.Test262.FunctionAlias.ObjectArgument.Scalar.value
#print axioms JsProof.Test262.FunctionAlias.Copy.text
#print axioms JsProof.Test262.FunctionAlias.Copy.update
#print axioms JsProof.Test262.FunctionAlias.Copy.changed
#print axioms JsProof.Test262.FunctionAlias.Copy.local_only
#print axioms JsProof.Test262.FunctionAlias.Copy.two
#print axioms JsProof.Test262.FunctionAlias.Copy.first
#print axioms JsProof.Test262.FunctionAlias.Copy.createGlobal
#print axioms JsProof.Test262.FunctionAlias.Copy.declared
#print axioms JsProof.Test262.FunctionAlias.Copy.set
#print axioms JsProof.Test262.FunctionAlias.Copy.setupGlobals
#print axioms JsProof.Test262.FunctionAlias.Copy.get
#print axioms JsProof.Test262.FunctionAlias.Copy.run
#print axioms JsProof.Test262.FunctionAlias.Copy.missing
#print axioms JsProof.Test262.FunctionAlias.Copy.descriptors
#print axioms JsProof.Test262.FunctionAlias.Copy.both
#print axioms JsProof.Test262.FunctionAlias.Slot.context
#print axioms JsProof.Test262.FunctionAlias.Slot.bind
#print axioms JsProof.Test262.FunctionAlias.Slot.localOrGlobal
#print axioms JsProof.Test262.FunctionAlias.Slot.body
#print axioms JsProof.Test262.FunctionAlias.Slot.returned
#print axioms JsProof.Test262.FunctionAlias.Slot.run
#print axioms JsProof.Test262.FunctionAlias.Slot.retained
#print axioms JsProof.Test262.FunctionAlias.PrivateName.Kind
#print axioms JsProof.Test262.FunctionAlias.PrivateName.Kind.names
#print axioms JsProof.Test262.FunctionAlias.PrivateName.Kind.args
#print axioms JsProof.Test262.FunctionAlias.PrivateName.realm
#print axioms JsProof.Test262.FunctionAlias.PrivateName.captured
#print axioms JsProof.Test262.FunctionAlias.PrivateName.body
#print axioms JsProof.Test262.FunctionAlias.PrivateName.original
#print axioms JsProof.Test262.FunctionAlias.PrivateName.alternate
#print axioms JsProof.Test262.FunctionAlias.PrivateName.five
#print axioms JsProof.Test262.FunctionAlias.PrivateName.private_scope
#print axioms JsProof.Test262.FunctionAlias.PrivateName.original_returns
#print axioms JsProof.Test262.FunctionAlias.PrivateName.overrides
#print axioms JsProof.Test262.FunctionAlias.PrivateName.absent
#print axioms JsProof.Test262.FunctionAlias.PrivateName.run
#print axioms JsProof.Test262.FunctionAlias.PrivateName.results
#print axioms JsProof.Test262.FunctionAlias.PrivateName.outputs
#print axioms JsProof.Test262.FunctionAlias.Mode
#print axioms JsProof.Test262.FunctionAlias.Program
#print axioms JsProof.Test262.FunctionAlias.Program.mode
#print axioms JsProof.Test262.FunctionAlias.functionType
#print axioms JsProof.Test262.FunctionAlias.nest
#print axioms JsProof.Test262.FunctionAlias.execute
#print axioms JsProof.Test262.FunctionAlias.Program.actual
#print axioms JsProof.Test262.FunctionAlias.Program.required
#print axioms JsProof.Test262.FunctionAlias.check
#print axioms JsProof.Test262.FunctionAlias.run
#print axioms JsProof.Test262.FunctionAlias.normalized
#print axioms JsProof.Test262.FunctionAlias.check_iff
#print axioms JsProof.Test262.FunctionAlias.strict_unbound
#print axioms JsProof.Test262.FunctionAlias.valid
#print axioms JsProof.Test262.FunctionAlias.piece
#print axioms JsProof.Test262.FunctionAlias.scan
#print axioms JsProof.Test262.FunctionAlias.lex
#print axioms JsProof.Test262.FunctionAlias.decode
#print axioms JsProof.Test262.FunctionAlias.cents
#print axioms JsProof.Test262.FunctionAlias.cents_shape
#print axioms JsProof.Test262.FunctionAlias.no_suffix
#print axioms JsProof.Test262.FunctionAlias.scalar
#print axioms JsProof.Test262.FunctionAlias.Read.name
#print axioms JsProof.Test262.FunctionAlias.Read.chain
#print axioms JsProof.Test262.FunctionAlias.Read.nested
#print axioms JsProof.Test262.FunctionAlias.Read.checkArg
#print axioms JsProof.Test262.FunctionAlias.Read.repeated
#print axioms JsProof.Test262.FunctionAlias.Read.argument
#print axioms JsProof.Test262.FunctionAlias.Read.copyError
#print axioms JsProof.Test262.FunctionAlias.Read.copy
#print axioms JsProof.Test262.FunctionAlias.Read.assignment
#print axioms JsProof.Test262.FunctionAlias.Read.textCheck
#print axioms JsProof.Test262.FunctionAlias.Read.numberCheck
#print axioms JsProof.Test262.FunctionAlias.Read.probe
#print axioms JsProof.Test262.FunctionAlias.Read.allocation
#print axioms JsProof.Test262.FunctionAlias.Read.alias
#print axioms JsProof.Test262.FunctionAlias.Read.absent
#print axioms JsProof.Test262.FunctionAlias.Read.privateCtor
#print axioms JsProof.Test262.FunctionAlias.grammar
#print axioms JsProof.Test262.FunctionAlias.read
#print axioms JsProof.Test262.FunctionAlias.read_iff
#print axioms JsProof.Test262.FunctionAlias.Pass
#print axioms JsProof.Test262.FunctionAlias.pass
#print axioms JsProof.Test262.FunctionAlias.pass_both
#print axioms JsProof.Test262.FunctionAlias.replay
#print axioms JsProof.Test262.FunctionAlias.Pass.result
#print axioms JsProof.Test262.FunctionAlias.Pass.sloppy
#print axioms JsProof.Test262.FunctionAlias.Tests.nested_ok
#print axioms JsProof.Test262.FunctionAlias.Tests.decimal_ok
#print axioms JsProof.Test262.FunctionAlias.Tests.wrong_number
#print axioms JsProof.Test262.FunctionAlias.Tests.extra_digit
#print axioms JsProof.Test262.FunctionAlias.Tests.suffix
#print axioms JsProof.Test262.FunctionAlias.Tests.bare
#print axioms JsProof.Test262.FunctionAlias.Tests.unclosed
#print axioms JsProof.Test262.FunctionAlias.Tests.leftover
#print axioms JsProof.Test262.FunctionAlias.Tests.wrong_mode
#print axioms JsProof.Test262.FunctionAlias.Tests.changed_text
#print axioms JsProof.Test262.FunctionAlias.Tests.outer_name
#print axioms JsProof.Test262.FunctionAlias.Tests.unchanged
#print axioms JsProof.Test262.FunctionAlias.Tests.implicit
#print axioms JsProof.Test262.FunctionAlias.Tests.restricted_inc
#print axioms JsProof.Test262.FunctionAlias.Tests.thirty_two
