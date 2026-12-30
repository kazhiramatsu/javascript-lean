import Test262SmSuperSelect
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmSuperSelect.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "class Base{constructor(){}}\nclass Mid extends Base {constructor(){super()}f(){return new super.constructor()}}\nclass Derived extends Mid{constructor(){super()}}\nlet d=new Derived();\nvar df=d.f();\nassert.sameValue(df.constructor,Base)" = some true := by kernel_rfl
example : inspect "class Base{constructor(){}}\nclass Mid extends Base {constructor(){super()}f(){return new super.constructor()}}\nclass Derived extends Mid{constructor(){super()}}\nlet d=new Derived();\nvar df=d.f();\nassert.sameValue(df.constructor,Derived)" = some false := by kernel_rfl
example : inspect "class Base{constructor(){}}\nclass Mid extends Base {constructor(){super()}f(){return\nnew super.constructor()}}\nclass Derived extends Mid{constructor(){super()}}\nlet d=new Derived();\nvar df=d.f();\nassert.sameValue(df.constructor,Base)" = none := by kernel_rfl
example : inspect "class Base{constructor(){}}\nclass Mid extends Base {constructor(){super()}f(){return new this.constructor()}}\nclass Derived extends Mid{constructor(){super()}}\nlet d=new Derived();\nvar df=d.f();\nassert.sameValue(df.constructor,Base)" = none := by kernel_rfl
example : inspect "class base{constructor(){} test(){return true}}\nlet standin={test(){return false}};\nclass derived extends base {constructor(){super()}test(){\nassert.sameValue(super.test(),true);\nObject.setPrototypeOf(derived.prototype,standin);\nassert.sameValue(super[\"test\"](),false)}}\nnew derived().test()" = some true := by kernel_rfl
example : inspect "class base{constructor(){} test(){return true}}\nlet standin={test(){return false}};\nclass derived extends base {constructor(){super()}test(){\nassert.sameValue(super.test(),true);\nObject.setPrototypeOf(derived.prototype,standin);\nassert.sameValue(super[\"test\"](),true)}}\nnew derived().test()" = some false := by kernel_rfl
example : inspect "class base{constructor(){} test(){return true}}\nlet standin={test(){return false}};\nclass derived extends base {constructor(){super()}test(){\nassert.sameValue(super.test(),true);\nObject.setPrototypeOf(base.prototype,standin);\nassert.sameValue(super[\"test\"](),false)}}\nnew derived().test()" = none := by kernel_rfl
example : inspect "class base{constructor(){} test(){return true}}\nlet standin={test(){return false}};\nclass derived extends base {constructor(){super()}test(){\nassert.sameValue(super.test(),true);\nObject.setPrototypeOf(derived.prototype,null);\nassert.sameValue(super[\"test\"](),false)}}\nnew derived().test()" = none := by kernel_rfl
example : inspect "class base{constructor(){} test(){return true}}\nlet standin={test(){return false}};\nclass derived extends base {constructor(){super()}test(){\nassert.sameValue(super.test(),true);\nObject.setPrototypeOf(derived.prototype,standin);\nassert.sameValue(super[\"test\"](),false)}}\nnew derived().test();evil()" = none := by kernel_rfl

end JsProof.Test262.SmSuperSelect.Tests

#print axioms JsProof.Test262.SmSuperSelect.lex
#print axioms JsProof.Test262.SmSuperSelect.ClassName
#print axioms JsProof.Test262.SmSuperSelect.Program
#print axioms JsProof.Test262.SmSuperSelect.expected
#print axioms JsProof.Test262.SmSuperSelect.construct
#print axioms JsProof.Test262.SmSuperSelect.boolean
#print axioms JsProof.Test262.SmSuperSelect.member
#print axioms JsProof.Test262.SmSuperSelect.check
#print axioms JsProof.Test262.SmSuperSelect.change
#print axioms JsProof.Test262.SmSuperSelect.parse
#print axioms JsProof.Test262.SmSuperSelect.New.classId
#print axioms JsProof.Test262.SmSuperSelect.New.base
#print axioms JsProof.Test262.SmSuperSelect.New.initial
#print axioms JsProof.Test262.SmSuperSelect.New.mid0
#print axioms JsProof.Test262.SmSuperSelect.New.home
#print axioms JsProof.Test262.SmSuperSelect.New.mid
#print axioms JsProof.Test262.SmSuperSelect.New.ready
#print axioms JsProof.Test262.SmSuperSelect.New.through
#print axioms JsProof.Test262.SmSuperSelect.New.outer
#print axioms JsProof.Test262.SmSuperSelect.New.first
#print axioms JsProof.Test262.SmSuperSelect.New.last
#print axioms JsProof.Test262.SmSuperSelect.New.select
#print axioms JsProof.Test262.SmSuperSelect.New.allocate
#print axioms JsProof.Test262.SmSuperSelect.New.Built
#print axioms JsProof.Test262.SmSuperSelect.New.built
#print axioms JsProof.Test262.SmSuperSelect.New.check
#print axioms JsProof.Test262.SmSuperSelect.New.check_iff
#print axioms JsProof.Test262.SmSuperSelect.Reparent.initial
#print axioms JsProof.Test262.SmSuperSelect.Reparent.root0
#print axioms JsProof.Test262.SmSuperSelect.Reparent.root
#print axioms JsProof.Test262.SmSuperSelect.Reparent.test
#print axioms JsProof.Test262.SmSuperSelect.Reparent.base
#print axioms JsProof.Test262.SmSuperSelect.Reparent.standin
#print axioms JsProof.Test262.SmSuperSelect.Reparent.decl
#print axioms JsProof.Test262.SmSuperSelect.Reparent.home0
#print axioms JsProof.Test262.SmSuperSelect.Reparent.home
#print axioms JsProof.Test262.SmSuperSelect.Reparent.ready
#print axioms JsProof.Test262.SmSuperSelect.Reparent.active
#print axioms JsProof.Test262.SmSuperSelect.Reparent.changed
#print axioms JsProof.Test262.SmSuperSelect.Reparent.invoke
#print axioms JsProof.Test262.SmSuperSelect.Reparent.call
#print axioms JsProof.Test262.SmSuperSelect.Reparent.Shape
#print axioms JsProof.Test262.SmSuperSelect.Reparent.shape
#print axioms JsProof.Test262.SmSuperSelect.Reparent.approved
#print axioms JsProof.Test262.SmSuperSelect.Reparent.Runs
#print axioms JsProof.Test262.SmSuperSelect.Reparent.select
#print axioms JsProof.Test262.SmSuperSelect.Reparent.approved_iff
#print axioms JsProof.Test262.SmSuperSelect.approved
#print axioms JsProof.Test262.SmSuperSelect.Runs
#print axioms JsProof.Test262.SmSuperSelect.approved_iff
#print axioms JsProof.Test262.SmSuperSelect.Pass
#print axioms JsProof.Test262.SmSuperSelect.verified
#print axioms JsProof.Test262.SmSuperSelect.Pass.replay
