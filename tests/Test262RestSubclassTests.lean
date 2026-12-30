import Test262RestSubclass
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.RestSubclass.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example (p q : Triple) : Exposed p q := exposed p q
example (p : Triple) : Effects true p p := effects true p p
example (p : Triple) : Effects false p p := effects false p p
example : (result ⟨4,5,6⟩ ⟨7,8,9⟩).node 13 = some (RestArguments.object (Triple.values ⟨4,5,6⟩)) := rfl

example : inspect "class Base {\n  constructor(...a) {\n    \n    assert.sameValue(arguments.length, a.length, \"same three cells for base\");\n    this.base = a;\n    var args = [];\n    for (var i = 0; i < arguments.length; ++i) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,a);\n  }\n}\nclass Child extends Base {\n  constructor(...b) {\n    super(8,9,0);\n    assert.sameValue(arguments.length, b.length, \"same three cells for child\");\n    this.child = b;\n    var args = [];\n    for (var i = 0; i < arguments.length; ++i) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,b);\n  }\n}\nvar c = new Child(5,6,7);\nassert.sameValue(c.child.length, 3, \"child size\");\nassert.sameValue(c.base.length, 3, \"base size\");\nassert.compareArray(c.child, [5,6,7]);\nassert.compareArray(c.base, [8,9,0]);" = some true := by kernel_rfl
example : inspect "class Base {\n  constructor(...a) {\n    \n    assert.sameValue(arguments.length, a.length, \"same three cells for base\");\n    this.base = a;\n    var args = [];\n    for (var i = 0; i < arguments.length; ++i) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,a);\n  }\n}\nclass Child extends Base {\n  constructor(...b) {\n    super(8,9,0);\n    assert.sameValue(arguments.length, b.length, \"same three cells for child\");\n    this.child = b;\n    var args = [];\n    for (var i = 0; i < arguments.length; ++i) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,b);\n  }\n}\nvar c = new Child(8,9,0);\nassert.sameValue(c.child.length, 3, \"child size\");\nassert.sameValue(c.base.length, 3, \"base size\");\nassert.compareArray(c.child, [5,6,7]);\nassert.compareArray(c.base, [8,9,0]);" = some false := by kernel_rfl
example : inspect "class Base {\n  constructor(...a) {\n    \n    assert.sameValue(arguments.length, a.length, \"same three cells for base\");\n    this.base = a;\n    var args = [];\n    for (var i = 0; i < arguments.length; ++i) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,a);\n  }\n}\nclass Child extends Base {\n  constructor(...b) {\n    super(5,6,7);\n    assert.sameValue(arguments.length, b.length, \"same three cells for child\");\n    this.child = b;\n    var args = [];\n    for (var i = 0; i < arguments.length; ++i) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,b);\n  }\n}\nvar c = new Child(5,6,7);\nassert.sameValue(c.child.length, 3, \"child size\");\nassert.sameValue(c.base.length, 3, \"base size\");\nassert.compareArray(c.child, [5,6,7]);\nassert.compareArray(c.base, [8,9,0]);" = some false := by kernel_rfl
example : inspect "class Base {\n  constructor(...a) {\n    \n    assert.sameValue(arguments.length, a.length, \"same three cells for base\");\n    this.base = a;\n    var args = [];\n    for (var i = 0; i < arguments.length; ++i) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,a);\n  }\n}\nclass Child extends Base {\n  constructor(...b) {\n    super(8,9,0);\n    assert.sameValue(arguments.length, b.length, \"same three cells for child\");\n    this.child = b;\n    var args = [];\n    for (var i = 0; i < arguments.length; ++i) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,b);\n  }\n}\nvar c = new Child(5,6,7);\nassert.sameValue(c.child.length, 3, \"child size\");\nassert.sameValue(c.base.length, 2, \"base size\");\nassert.compareArray(c.child, [5,6,7]);\nassert.compareArray(c.base, [8,9,0]);" = some false := by kernel_rfl
example : inspect "class Base {\n  constructor(...a) {\n    \n    assert.sameValue(arguments.length, a.length, \"same three cells for base\");\n    this.base = a;\n    var args = [];\n    for (var i = 0; i <= arguments.length; ++i) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,a);\n  }\n}\nclass Child extends Base {\n  constructor(...b) {\n    super(8,9,0);\n    assert.sameValue(arguments.length, b.length, \"same three cells for child\");\n    this.child = b;\n    var args = [];\n    for (var i = 0; i < arguments.length; ++i) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,b);\n  }\n}\nvar c = new Child(5,6,7);\nassert.sameValue(c.child.length, 3, \"child size\");\nassert.sameValue(c.base.length, 3, \"base size\");\nassert.compareArray(c.child, [5,6,7]);\nassert.compareArray(c.base, [8,9,0]);" = none := by kernel_rfl
example : inspect "class Base {\n  constructor(...a) {\n    \n    assert.sameValue(arguments.length, a.length, \"same three cells for base\");\n    this.base = a;\n    var args = [];\n    for (var i = 0; i < arguments.length; i++) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,a);\n  }\n}\nclass Child extends Base {\n  constructor(...b) {\n    super(8,9,0);\n    assert.sameValue(arguments.length, b.length, \"same three cells for child\");\n    this.child = b;\n    var args = [];\n    for (var i = 0; i < arguments.length; ++i) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,b);\n  }\n}\nvar c = new Child(5,6,7);\nassert.sameValue(c.child.length, 3, \"child size\");\nassert.sameValue(c.base.length, 3, \"base size\");\nassert.compareArray(c.child, [5,6,7]);\nassert.compareArray(c.base, [8,9,0]);" = none := by kernel_rfl
example : inspect "class Base {\n  constructor(...a) {\n    \n    assert.sameValue(arguments.length, a.length, \"same three cells for base\");\n    this.base = a;\n    var args = [];\n    for (var i = 0; i < arguments.length; ++i) {\n      args.push(arguments[0]);\n    }\n    assert.compareArray(args,a);\n  }\n}\nclass Child extends Base {\n  constructor(...b) {\n    super(8,9,0);\n    assert.sameValue(arguments.length, b.length, \"same three cells for child\");\n    this.child = b;\n    var args = [];\n    for (var i = 0; i < arguments.length; ++i) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,b);\n  }\n}\nvar c = new Child(5,6,7);\nassert.sameValue(c.child.length, 3, \"child size\");\nassert.sameValue(c.base.length, 3, \"base size\");\nassert.compareArray(c.child, [5,6,7]);\nassert.compareArray(c.base, [8,9,0]);" = none := by kernel_rfl
example : inspect "class Base {\n  constructor(...a) {\n    \n    assert.sameValue(arguments.length, a.length, \"same three cells for base\");\n    this.base = a;\n    var args = [];\n    for (var i = 0; i < arguments.length; ++i) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,a);\n  }\n}\nclass Child extends Base {\n  constructor(b) {\n    super(8,9,0);\n    assert.sameValue(arguments.length, b.length, \"same three cells for child\");\n    this.child = b;\n    var args = [];\n    for (var i = 0; i < arguments.length; ++i) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,b);\n  }\n}\nvar c = new Child(5,6,7);\nassert.sameValue(c.child.length, 3, \"child size\");\nassert.sameValue(c.base.length, 3, \"base size\");\nassert.compareArray(c.child, [5,6,7]);\nassert.compareArray(c.base, [8,9,0]);" = none := by kernel_rfl
example : inspect "class Base {\n  constructor(...a) {\n    \n    assert.sameValue(arguments.length, a.length, \"same three cells for base\");\n    this.base = a;\n    var args = [];\n    for (var i = 0; i < arguments.length; ++i) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,a);\n  }\n}\nclass Child extends Base {\n  constructor(...b) {\n    super(8,9,0);\n    assert.sameValue(arguments.length, b.length, \"same three cells for child\");\n    this.base = b;\n    var args = [];\n    for (var i = 0; i < arguments.length; ++i) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,b);\n  }\n}\nvar c = new Child(5,6,7);\nassert.sameValue(c.child.length, 3, \"child size\");\nassert.sameValue(c.base.length, 3, \"base size\");\nassert.compareArray(c.child, [5,6,7]);\nassert.compareArray(c.base, [8,9,0]);" = none := by kernel_rfl
example : inspect "class Base {\n  constructor(...a) {\n    \n    assert.sameValue(arguments.length, a.length, \"same three cells for base\");\n    this.base = a;\n    var args = [];\n    for (var i = 0; i < arguments.length; ++i) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,a);\n  }\n}\nclass Child extends Base {\n  constructor(...b) {\n    \n    assert.sameValue(arguments.length, b.length, \"same three cells for child\");\n    this.child = b;\n    var args = [];\n    for (var i = 0; i < arguments.length; ++i) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,b);\n  }\n}\nvar c = new Child(5,6,7);\nassert.sameValue(c.child.length, 3, \"child size\");\nassert.sameValue(c.base.length, 3, \"base size\");\nassert.compareArray(c.child, [5,6,7]);\nassert.compareArray(c.base, [8,9,0]);" = none := by kernel_rfl
example : inspect "class Base {\n  constructor(...a) {\n    \n    assert.sameValue(arguments.length, a.length, \"same three cells for base\");\n    this.base = a;\n    var args = [];\n    for (var i = 0; i < arguments.length; ++i) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,a);\n  }\n}\nclass Child extends Base {\n  constructor(...b) {\n    super(8,9,0); super(8,9,0);\n    assert.sameValue(arguments.length, b.length, \"same three cells for child\");\n    this.child = b;\n    var args = [];\n    for (var i = 0; i < arguments.length; ++i) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,b);\n  }\n}\nvar c = new Child(5,6,7);\nassert.sameValue(c.child.length, 3, \"child size\");\nassert.sameValue(c.base.length, 3, \"base size\");\nassert.compareArray(c.child, [5,6,7]);\nassert.compareArray(c.base, [8,9,0]);" = none := by kernel_rfl
example : inspect "class Base {\n  constructor(...a) {\n    \n    assert.sameValue(arguments.length, a.length, \"same three cells for base\");\n    this.base = a;\n    var args = [];\n    for (var i = 0; i < arguments.length; ++i) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,a);\n  }\n}\nclass Child extends Base {\n  constructor(...b) {\n    super(8,9);\n    assert.sameValue(arguments.length, b.length, \"same three cells for child\");\n    this.child = b;\n    var args = [];\n    for (var i = 0; i < arguments.length; ++i) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,b);\n  }\n}\nvar c = new Child(5,6,7);\nassert.sameValue(c.child.length, 3, \"child size\");\nassert.sameValue(c.base.length, 3, \"base size\");\nassert.compareArray(c.child, [5,6,7]);\nassert.compareArray(c.base, [8,9,0]);" = none := by kernel_rfl
example : inspect "class Base {\n  constructor(...a) {\n    \n    assert.sameValue(arguments.length, a.length, \"same three cells for base\");\n    this.base = a;\n    var args = [];\n    for (var i = 0; i < arguments.length; ++i) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,a);\n  }\n}\nclass Child extends Base {\n  constructor(...b) {\n    super(8,9,0);\n    assert.sameValue(arguments.length, b.length, \"same three cells for child\");\n    this.child = b;\n    var args = [];\n    for (var i = 0; i < arguments.length; ++i) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,a);\n  }\n}\nvar c = new Child(5,6,7);\nassert.sameValue(c.child.length, 3, \"child size\");\nassert.sameValue(c.base.length, 3, \"base size\");\nassert.compareArray(c.child, [5,6,7]);\nassert.compareArray(c.base, [8,9,0]);" = none := by kernel_rfl
example : inspect "class Base {\n  constructor(...a) {\n    \n    assert.sameValue(arguments.length, a.length, \"same three cells for base\");\n    this.base = a;\n    var args = [];\n    for (var i = 0; i < arguments.length; ++i) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,a);\n  }\n}\nclass Child {\n  constructor(...b) {\n    super(8,9,0);\n    assert.sameValue(arguments.length, b.length, \"same three cells for child\");\n    this.child = b;\n    var args = [];\n    for (var i = 0; i < arguments.length; ++i) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,b);\n  }\n}\nvar c = new Child(5,6,7);\nassert.sameValue(c.child.length, 3, \"child size\");\nassert.sameValue(c.base.length, 3, \"base size\");\nassert.compareArray(c.child, [5,6,7]);\nassert.compareArray(c.base, [8,9,0]);" = none := by kernel_rfl
example : inspect "class Base {\n  constructor(...a) {\n    \n    assert.sameValue(arguments.length, a.length, \"same three cells for base\");\n    this.base = a;\n    var args = [];\n    for (var i = 0; i < arguments.length; ++i) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,a);\n  }\n}\nclass Child extends Base {\n  constructor(...b) {\n    super(8,9,0);\n    assert.sameValue(arguments.length, b.length, \"same three cells for child\");\n    this.child = b;\n    var args = [];\n    for (var i = 0; i < arguments.length; ++i) {\n      args.push(arguments[i]);\n    }\n    assert.compareArray(args,b);\n  }\n}\nvar c = new Child(5,6,7);\nassert.sameValue(c.child.length, 3, \"child size\");\nassert.sameValue(c.base.length, 3, \"base size\");\nassert.compareArray(c.child, [5,6,7]);\nassert.compareArray(c.base, [8,9,0]);\nc.base = [];" = none := by kernel_rfl

end JsProof.Test262.RestSubclass.Tests

#print axioms JsProof.Test262.RestSubclass.Triple
#print axioms JsProof.Test262.RestSubclass.Triple.values
#print axioms JsProof.Test262.RestSubclass.view
#print axioms JsProof.Test262.RestSubclass.all
#print axioms JsProof.Test262.RestSubclass.full
#print axioms JsProof.Test262.RestSubclass.Step
#print axioms JsProof.Test262.RestSubclass.Copied
#print axioms JsProof.Test262.RestSubclass.copy
#print axioms JsProof.Test262.RestSubclass.no_alias
#print axioms JsProof.Test262.RestSubclass.rootProto
#print axioms JsProof.Test262.RestSubclass.originProto
#print axioms JsProof.Test262.RestSubclass.fresh_set
#print axioms JsProof.Test262.RestSubclass.Clean
#print axioms JsProof.Test262.RestSubclass.step
#print axioms JsProof.Test262.RestSubclass.copied
#print axioms JsProof.Test262.RestSubclass.slot
#print axioms JsProof.Test262.RestSubclass.blank
#print axioms JsProof.Test262.RestSubclass.start
#print axioms JsProof.Test262.RestSubclass.reserved
#print axioms JsProof.Test262.RestSubclass.base
#print axioms JsProof.Test262.RestSubclass.child
#print axioms JsProof.Test262.RestSubclass.names
#print axioms JsProof.Test262.RestSubclass.baseKey
#print axioms JsProof.Test262.RestSubclass.childKey
#print axioms JsProof.Test262.RestSubclass.receiver
#print axioms JsProof.Test262.RestSubclass.Layout
#print axioms JsProof.Test262.RestSubclass.layout
#print axioms JsProof.Test262.RestSubclass.actuals
#print axioms JsProof.Test262.RestSubclass.prepare
#print axioms JsProof.Test262.RestSubclass.Initialized
#print axioms JsProof.Test262.RestSubclass.initialized
#print axioms JsProof.Test262.RestSubclass.outer
#print axioms JsProof.Test262.RestSubclass.allocated
#print axioms JsProof.Test262.RestSubclass.inner
#print axioms JsProof.Test262.RestSubclass.parentInstance
#print axioms JsProof.Test262.RestSubclass.stored
#print axioms JsProof.Test262.RestSubclass.afterBase
#print axioms JsProof.Test262.RestSubclass.childInstance
#print axioms JsProof.Test262.RestSubclass.afterChild
#print axioms JsProof.Test262.RestSubclass.built
#print axioms JsProof.Test262.RestSubclass.result
#print axioms JsProof.Test262.RestSubclass.baseBody
#print axioms JsProof.Test262.RestSubclass.invoke
#print axioms JsProof.Test262.RestSubclass.Entered
#print axioms JsProof.Test262.RestSubclass.entered
#print axioms JsProof.Test262.RestSubclass.base_loop
#print axioms JsProof.Test262.RestSubclass.child_loop
#print axioms JsProof.Test262.RestSubclass.Effects
#print axioms JsProof.Test262.RestSubclass.effects
#print axioms JsProof.Test262.RestSubclass.Readback
#print axioms JsProof.Test262.RestSubclass.field
#print axioms JsProof.Test262.RestSubclass.fin
#print axioms JsProof.Test262.RestSubclass.Exposed
#print axioms JsProof.Test262.RestSubclass.exposed
#print axioms JsProof.Test262.RestSubclass.lex
#print axioms JsProof.Test262.RestSubclass.scanned
#print axioms JsProof.Test262.RestSubclass.Program
#print axioms JsProof.Test262.RestSubclass.approved
#print axioms JsProof.Test262.RestSubclass.Observed
#print axioms JsProof.Test262.RestSubclass.evaluated
#print axioms JsProof.Test262.RestSubclass.header
#print axioms JsProof.Test262.RestSubclass.statements
#print axioms JsProof.Test262.RestSubclass.triple
#print axioms JsProof.Test262.RestSubclass.size
#print axioms JsProof.Test262.RestSubclass.expected
#print axioms JsProof.Test262.RestSubclass.parse
#print axioms JsProof.Test262.RestSubclass.Pass
#print axioms JsProof.Test262.RestSubclass.verified
#print axioms JsProof.Test262.RestSubclass.Pass.replay
