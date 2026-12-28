import Test262RelationBrand
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.RelationBrand.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


def loose (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parseSloppy ts with
    | none => false
    | some p => check p

def classBody := "class Class{#field;static isNameIn(value){return #field in value;}}"
def shadow := "let Child;class Parent{#field;static init(){Child=class{#field;static isNameIn(value){return #field in value;}};}}Parent.init();"
def getter := "let count=0;class Class{get #accessor(){count+=1;}static isNameIn(value){return #accessor in value;}}"
def generator := "class C{#field;static *isNameIn(){return #field in (yield);}}"
def call1 := "let iter1=C.isNameIn();iter1.next();assert.sameValue(iter1.next({}).value,false);"
def call2 := "let iter2=C.isNameIn();iter2.next();assert.sameValue(iter2.next(new C()).value,true);"
def binding := "var yield;yield={};assert.sameValue('' in (yield),false);yield={'':0};assert.sameValue('' in (yield),true);"

theorem nearer : test (shadow ++ "assert.sameValue(Child.isNameIn(new Parent()),false);") = true := by kernel_rfl
theorem getterValue : test (getter ++ "assert.sameValue(Class.isNameIn(new Class()),true);assert.sameValue(count,0);") = true := by kernel_rfl
theorem receives : test (generator ++ call1 ++ call2) = true := by kernel_rfl
theorem wrongParent : test (shadow ++ "assert.sameValue(Child.isNameIn(new Parent()),true);") = false := by kernel_rfl
theorem noRead : test (getter ++ "assert.sameValue(Class.isNameIn({}),false);assert.sameValue(count,1);") = false := by kernel_rfl
theorem noEval : test (classBody ++ "assert.sameValue(Class.isNameIn({}),eval('false'));") = false := by kernel_rfl
theorem publicIsSeparate : test (classBody ++ "assert.sameValue(Class.isNameIn({'':0}),false);") = true := by kernel_rfl
theorem noResume : test (generator ++ call1 ++ "let iter2=C.isNameIn();assert.sameValue(iter2.next(new C()).value,true);") = false := by kernel_rfl
theorem dropped : test (generator ++ call1) = false := by kernel_rfl
theorem unbound : test "class Class{#field;static isNameIn(value){return #method in value;}}assert.sameValue(Class.isNameIn({}),false);" = false := by kernel_rfl
theorem split : test "class Class{# field;static isNameIn(value){return #field in value;}}assert.sameValue(Class.isNameIn({}),false);" = false := by kernel_rfl
theorem returnLine : test "class Class{#field;static isNameIn(value){return\n#field in value;}}assert.sameValue(Class.isNameIn({}),false);" = false := by kernel_rfl
theorem sloppy : loose binding = true := by kernel_rfl
theorem strict : test binding = false := by kernel_rfl

end JsProof.Test262.RelationBrand.Tests

#print axioms JsProof.Test262.RelationBrand.Token
#print axioms JsProof.Test262.RelationBrand.Tokens
#print axioms JsProof.Test262.RelationBrand.Tag
#print axioms JsProof.Test262.RelationBrand.scan
#print axioms JsProof.Test262.RelationBrand.lex
#print axioms JsProof.Test262.RelationBrand.Kind
#print axioms JsProof.Test262.RelationBrand.Kind.label
#print axioms JsProof.Test262.RelationBrand.Form
#print axioms JsProof.Test262.RelationBrand.Source
#print axioms JsProof.Test262.RelationBrand.Counter
#print axioms JsProof.Test262.RelationBrand.Counter.name
#print axioms JsProof.Test262.RelationBrand.Probe
#print axioms JsProof.Test262.RelationBrand.Program
#print axioms JsProof.Test262.RelationBrand.frame
#print axioms JsProof.Test262.RelationBrand.declares
#print axioms JsProof.Test262.RelationBrand.Gate
#print axioms JsProof.Test262.RelationBrand.found
#print axioms JsProof.Test262.RelationBrand.membership
#print axioms JsProof.Test262.RelationBrand.Checked
#print axioms JsProof.Test262.RelationBrand.membership_iff
#print axioms JsProof.Test262.RelationBrand.closest
#print axioms JsProof.Test262.RelationBrand.installed
#print axioms JsProof.Test262.RelationBrand.shadowed
#print axioms JsProof.Test262.RelationBrand.not_inherited
#print axioms JsProof.Test262.RelationBrand.getter_not_read
#print axioms JsProof.Test262.RelationBrand.method_not_called
#print axioms JsProof.Test262.RelationBrand.deny
#print axioms JsProof.Test262.RelationBrand.hidden
#print axioms JsProof.Test262.RelationBrand.decl
#print axioms JsProof.Test262.RelationBrand.owner
#print axioms JsProof.Test262.RelationBrand.install
#print axioms JsProof.Test262.RelationBrand.Installed
#print axioms JsProof.Test262.RelationBrand.install_iff
#print axioms JsProof.Test262.RelationBrand.beginClass
#print axioms JsProof.Test262.RelationBrand.nested
#print axioms JsProof.Test262.RelationBrand.setup
#print axioms JsProof.Test262.RelationBrand.literal
#print axioms JsProof.Test262.RelationBrand.make
#print axioms JsProof.Test262.RelationBrand.Made
#print axioms JsProof.Test262.RelationBrand.make_iff
#print axioms JsProof.Test262.RelationBrand.identified
#print axioms JsProof.Test262.RelationBrand.Phase
#print axioms JsProof.Test262.RelationBrand.Iter
#print axioms JsProof.Test262.RelationBrand.truth
#print axioms JsProof.Test262.RelationBrand.result
#print axioms JsProof.Test262.RelationBrand.readValue
#print axioms JsProof.Test262.RelationBrand.extract
#print axioms JsProof.Test262.RelationBrand.start
#print axioms JsProof.Test262.RelationBrand.pause
#print axioms JsProof.Test262.RelationBrand.resume
#print axioms JsProof.Test262.RelationBrand.paused
#print axioms JsProof.Test262.RelationBrand.resumed
#print axioms JsProof.Test262.RelationBrand.completed
#print axioms JsProof.Test262.RelationBrand.iterate
#print axioms JsProof.Test262.RelationBrand.Iterated
#print axioms JsProof.Test262.RelationBrand.iterate_iff
#print axioms JsProof.Test262.RelationBrand.Read.take
#print axioms JsProof.Test262.RelationBrand.Read.bool
#print axioms JsProof.Test262.RelationBrand.Read.afterReturn
#print axioms JsProof.Test262.RelationBrand.Read.hidden
#print axioms JsProof.Test262.RelationBrand.Read.field
#print axioms JsProof.Test262.RelationBrand.Read.increment
#print axioms JsProof.Test262.RelationBrand.Read.member
#print axioms JsProof.Test262.RelationBrand.Read.staticMethod
#print axioms JsProof.Test262.RelationBrand.Read.zero
#print axioms JsProof.Test262.RelationBrand.Read.direct
#print axioms JsProof.Test262.RelationBrand.Read.child
#print axioms JsProof.Test262.RelationBrand.Read.same
#print axioms JsProof.Test262.RelationBrand.Read.result
#print axioms JsProof.Test262.RelationBrand.Read.literal
#print axioms JsProof.Test262.RelationBrand.Read.instanceOf
#print axioms JsProof.Test262.RelationBrand.Read.counter
#print axioms JsProof.Test262.RelationBrand.Read.answer
#print axioms JsProof.Test262.RelationBrand.Read.probes
#print axioms JsProof.Test262.RelationBrand.Read.present
#print axioms JsProof.Test262.RelationBrand.Read.introC
#print axioms JsProof.Test262.RelationBrand.Read.named
#print axioms JsProof.Test262.RelationBrand.Read.assigned
#print axioms JsProof.Test262.RelationBrand.Read.pair
#print axioms JsProof.Test262.RelationBrand.Read.generator
#print axioms JsProof.Test262.RelationBrand.Read.generatorCall
#print axioms JsProof.Test262.RelationBrand.Read.sequence
#print axioms JsProof.Test262.RelationBrand.parse
#print axioms JsProof.Test262.RelationBrand.parseSloppy
#print axioms JsProof.Test262.RelationBrand.Counters
#print axioms JsProof.Test262.RelationBrand.Counters.read
#print axioms JsProof.Test262.RelationBrand.World
#print axioms JsProof.Test262.RelationBrand.assign
#print axioms JsProof.Test262.RelationBrand.named
#print axioms JsProof.Test262.RelationBrand.assignment
#print axioms JsProof.Test262.RelationBrand.ordinary
#print axioms JsProof.Test262.RelationBrand.after
#print axioms JsProof.Test262.RelationBrand.Ordinary
#print axioms JsProof.Test262.RelationBrand.ordinary_eq
#print axioms JsProof.Test262.RelationBrand.ordinary_iff
#print axioms JsProof.Test262.RelationBrand.answer
#print axioms JsProof.Test262.RelationBrand.Answer
#print axioms JsProof.Test262.RelationBrand.answer_iff
#print axioms JsProof.Test262.RelationBrand.Answer.counters
#print axioms JsProof.Test262.RelationBrand.execute
#print axioms JsProof.Test262.RelationBrand.Executed
#print axioms JsProof.Test262.RelationBrand.execute_iff
#print axioms JsProof.Test262.RelationBrand.Executed.counters
#print axioms JsProof.Test262.RelationBrand.stable
#print axioms JsProof.Test262.RelationBrand.run
#print axioms JsProof.Test262.RelationBrand.Effects
#print axioms JsProof.Test262.RelationBrand.check
#print axioms JsProof.Test262.RelationBrand.check_iff
#print axioms JsProof.Test262.RelationBrand.Pass
#print axioms JsProof.Test262.RelationBrand.pass_both
#print axioms JsProof.Test262.RelationBrand.replay
#print axioms JsProof.Test262.RelationBrand.PassSloppy
#print axioms JsProof.Test262.RelationBrand.pass_sloppy
#print axioms JsProof.Test262.RelationBrand.replay_sloppy
#print axioms JsProof.Test262.RelationBrand.reached
#print axioms JsProof.Test262.RelationBrand.zero
#print axioms JsProof.Test262.RelationBrand.Tests.nearer
#print axioms JsProof.Test262.RelationBrand.Tests.getterValue
#print axioms JsProof.Test262.RelationBrand.Tests.receives
#print axioms JsProof.Test262.RelationBrand.Tests.wrongParent
#print axioms JsProof.Test262.RelationBrand.Tests.noRead
#print axioms JsProof.Test262.RelationBrand.Tests.noEval
#print axioms JsProof.Test262.RelationBrand.Tests.publicIsSeparate
#print axioms JsProof.Test262.RelationBrand.Tests.noResume
#print axioms JsProof.Test262.RelationBrand.Tests.dropped
#print axioms JsProof.Test262.RelationBrand.Tests.unbound
#print axioms JsProof.Test262.RelationBrand.Tests.split
#print axioms JsProof.Test262.RelationBrand.Tests.returnLine
#print axioms JsProof.Test262.RelationBrand.Tests.sloppy
#print axioms JsProof.Test262.RelationBrand.Tests.strict
