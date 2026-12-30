import Test262SmSuperPrimitive
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmSuperPrimitive.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "class Alpha{ get prop_this(){return this} }\nvar g_prop_this=\"prop_this\";\nclass Omega extends Alpha{super_prop(){return super.prop_this}\nsuper_elem(){return super[g_prop_this]}}\nvar barsym=Symbol(\"synthetic\");\nassert.sameValue(new Omega().super_prop.call(71),71);\nassert.sameValue(new Omega().super_prop.call(\"toy\"),\"toy\");\nassert.sameValue(new Omega().super_prop.call(false),false);\nassert.sameValue(new Omega().super_prop.call(barsym),barsym);\nassert.sameValue(new Omega().super_prop.call(null),null);\nassert.sameValue(new Omega().super_prop.call(undefined),undefined);\nassert.sameValue(new Omega().super_elem.call(71),71);\nassert.sameValue(new Omega().super_elem.call(\"toy\"),\"toy\");\nassert.sameValue(new Omega().super_elem.call(false),false);\nassert.sameValue(new Omega().super_elem.call(barsym),barsym);\nassert.sameValue(new Omega().super_elem.call(null),null);\nassert.sameValue(new Omega().super_elem.call(undefined),undefined);" = some true := by kernel_rfl
example : inspect "class Alpha{ get prop_this(){return this} }\nvar g_prop_this=\"prop_this\";\nclass Omega extends Alpha{super_prop(){return super.prop_this}\nsuper_elem(){return super[g_prop_this]}}\nvar barsym=Symbol(\"synthetic\");\nassert.sameValue(new Omega().super_prop.call(71),71);\nassert.sameValue(new Omega().super_prop.call(\"toy\"),\"toy\");\nassert.sameValue(new Omega().super_prop.call(false),false);\nassert.sameValue(new Omega().super_prop.call(barsym),barsym);\nassert.sameValue(new Omega().super_prop.call(null),undefined);\nassert.sameValue(new Omega().super_prop.call(undefined),undefined);\nassert.sameValue(new Omega().super_elem.call(71),71);\nassert.sameValue(new Omega().super_elem.call(\"toy\"),\"toy\");\nassert.sameValue(new Omega().super_elem.call(false),false);\nassert.sameValue(new Omega().super_elem.call(barsym),barsym);\nassert.sameValue(new Omega().super_elem.call(null),null);\nassert.sameValue(new Omega().super_elem.call(undefined),undefined);" = some false := by kernel_rfl
example : inspect "class Alpha{ get prop_this(){return this} }\nvar g_prop_this=\"prop_this\";\nclass Omega extends Alpha{super_prop(){return super.prop_this}\nsuper_elem(){return super[g_prop_this]}}\nvar barsym=Symbol(\"synthetic\");\nassert.sameValue(new Omega().super_prop.call(71),71);\nassert.sameValue(new Omega().super_prop.call(\"toy\"),\"toy\");\nassert.sameValue(new Omega().super_prop.call(false),false);\nassert.sameValue(new Omega().super_prop.call(barsym),\"synthetic\");\nassert.sameValue(new Omega().super_prop.call(null),null);\nassert.sameValue(new Omega().super_prop.call(undefined),undefined);\nassert.sameValue(new Omega().super_elem.call(71),71);\nassert.sameValue(new Omega().super_elem.call(\"toy\"),\"toy\");\nassert.sameValue(new Omega().super_elem.call(false),false);\nassert.sameValue(new Omega().super_elem.call(barsym),barsym);\nassert.sameValue(new Omega().super_elem.call(null),null);\nassert.sameValue(new Omega().super_elem.call(undefined),undefined);" = some false := by kernel_rfl
example : inspect "class Alpha{ get prop_this(){return this} }\nvar g_prop_this=\"prop_other\";\nclass Omega extends Alpha{super_prop(){return super.prop_this}\nsuper_elem(){return super[g_prop_this]}}\nvar barsym=Symbol(\"synthetic\");\nassert.sameValue(new Omega().super_prop.call(71),71);\nassert.sameValue(new Omega().super_prop.call(\"toy\"),\"toy\");\nassert.sameValue(new Omega().super_prop.call(false),false);\nassert.sameValue(new Omega().super_prop.call(barsym),barsym);\nassert.sameValue(new Omega().super_prop.call(null),null);\nassert.sameValue(new Omega().super_prop.call(undefined),undefined);\nassert.sameValue(new Omega().super_elem.call(71),71);\nassert.sameValue(new Omega().super_elem.call(\"toy\"),\"toy\");\nassert.sameValue(new Omega().super_elem.call(false),false);\nassert.sameValue(new Omega().super_elem.call(barsym),barsym);\nassert.sameValue(new Omega().super_elem.call(null),null);\nassert.sameValue(new Omega().super_elem.call(undefined),undefined);" = none := by kernel_rfl
example : inspect "class Alpha{ get prop_this(){return this} }\nvar g_prop_this=\"prop_this\";\nclass Omega extends Alpha{super_prop(){return\nsuper.prop_this}\nsuper_elem(){return super[g_prop_this]}}\nvar barsym=Symbol(\"synthetic\");\nassert.sameValue(new Omega().super_prop.call(71),71);\nassert.sameValue(new Omega().super_prop.call(\"toy\"),\"toy\");\nassert.sameValue(new Omega().super_prop.call(false),false);\nassert.sameValue(new Omega().super_prop.call(barsym),barsym);\nassert.sameValue(new Omega().super_prop.call(null),null);\nassert.sameValue(new Omega().super_prop.call(undefined),undefined);\nassert.sameValue(new Omega().super_elem.call(71),71);\nassert.sameValue(new Omega().super_elem.call(\"toy\"),\"toy\");\nassert.sameValue(new Omega().super_elem.call(false),false);\nassert.sameValue(new Omega().super_elem.call(barsym),barsym);\nassert.sameValue(new Omega().super_elem.call(null),null);\nassert.sameValue(new Omega().super_elem.call(undefined),undefined);" = none := by kernel_rfl
example : inspect "class Alpha{ get prop_this(){return globalThis} }\nvar g_prop_this=\"prop_this\";\nclass Omega extends Alpha{super_prop(){return super.prop_this}\nsuper_elem(){return super[g_prop_this]}}\nvar barsym=Symbol(\"synthetic\");\nassert.sameValue(new Omega().super_prop.call(71),71);\nassert.sameValue(new Omega().super_prop.call(\"toy\"),\"toy\");\nassert.sameValue(new Omega().super_prop.call(false),false);\nassert.sameValue(new Omega().super_prop.call(barsym),barsym);\nassert.sameValue(new Omega().super_prop.call(null),null);\nassert.sameValue(new Omega().super_prop.call(undefined),undefined);\nassert.sameValue(new Omega().super_elem.call(71),71);\nassert.sameValue(new Omega().super_elem.call(\"toy\"),\"toy\");\nassert.sameValue(new Omega().super_elem.call(false),false);\nassert.sameValue(new Omega().super_elem.call(barsym),barsym);\nassert.sameValue(new Omega().super_elem.call(null),null);\nassert.sameValue(new Omega().super_elem.call(undefined),undefined);" = none := by kernel_rfl
example : inspect "class Symbol{ get prop_this(){return this} }\nvar g_prop_this=\"prop_this\";\nclass Omega extends Symbol{super_prop(){return super.prop_this}\nsuper_elem(){return super[g_prop_this]}}\nvar barsym=Symbol(\"synthetic\");\nassert.sameValue(new Omega().super_prop.call(71),71);\nassert.sameValue(new Omega().super_prop.call(\"toy\"),\"toy\");\nassert.sameValue(new Omega().super_prop.call(false),false);\nassert.sameValue(new Omega().super_prop.call(barsym),barsym);\nassert.sameValue(new Omega().super_prop.call(null),null);\nassert.sameValue(new Omega().super_prop.call(undefined),undefined);\nassert.sameValue(new Omega().super_elem.call(71),71);\nassert.sameValue(new Omega().super_elem.call(\"toy\"),\"toy\");\nassert.sameValue(new Omega().super_elem.call(false),false);\nassert.sameValue(new Omega().super_elem.call(barsym),barsym);\nassert.sameValue(new Omega().super_elem.call(null),null);\nassert.sameValue(new Omega().super_elem.call(undefined),undefined);" = none := by kernel_rfl
example : inspect "class Alpha{ get prop_this(){return this} }\nvar g_prop_this=\"prop_this\";\nclass Omega extends Alpha{super_prop(){return super.prop_this}\nsuper_elem(){return super[g_prop_this]}}\nvar barsym=Symbol(\"synthetic\");\nassert.sameValue(new Alpha().super_prop.call(71),71);\nassert.sameValue(new Omega().super_prop.call(\"toy\"),\"toy\");\nassert.sameValue(new Omega().super_prop.call(false),false);\nassert.sameValue(new Omega().super_prop.call(barsym),barsym);\nassert.sameValue(new Omega().super_prop.call(null),null);\nassert.sameValue(new Omega().super_prop.call(undefined),undefined);\nassert.sameValue(new Omega().super_elem.call(71),71);\nassert.sameValue(new Omega().super_elem.call(\"toy\"),\"toy\");\nassert.sameValue(new Omega().super_elem.call(false),false);\nassert.sameValue(new Omega().super_elem.call(barsym),barsym);\nassert.sameValue(new Omega().super_elem.call(null),null);\nassert.sameValue(new Omega().super_elem.call(undefined),undefined);" = none := by kernel_rfl

end JsProof.Test262.SmSuperPrimitive.Tests

#print axioms JsProof.Test262.SmSuperPrimitive.lex
#print axioms JsProof.Test262.SmSuperPrimitive.Input
#print axioms JsProof.Test262.SmSuperPrimitive.Probe
#print axioms JsProof.Test262.SmSuperPrimitive.Program
#print axioms JsProof.Test262.SmSuperPrimitive.input
#print axioms JsProof.Test262.SmSuperPrimitive.name
#print axioms JsProof.Test262.SmSuperPrimitive.readOne
#print axioms JsProof.Test262.SmSuperPrimitive.readSix
#print axioms JsProof.Test262.SmSuperPrimitive.ret
#print axioms JsProof.Test262.SmSuperPrimitive.validName
#print axioms JsProof.Test262.SmSuperPrimitive.parse
#print axioms JsProof.Test262.SmSuperPrimitive.prop
#print axioms JsProof.Test262.SmSuperPrimitive.acc
#print axioms JsProof.Test262.SmSuperPrimitive.root
#print axioms JsProof.Test262.SmSuperPrimitive.parent
#print axioms JsProof.Test262.SmSuperPrimitive.base
#print axioms JsProof.Test262.SmSuperPrimitive.h0
#print axioms JsProof.Test262.SmSuperPrimitive.h1
#print axioms JsProof.Test262.SmSuperPrimitive.home
#print axioms JsProof.Test262.SmSuperPrimitive.layout
#print axioms JsProof.Test262.SmSuperPrimitive.m
#print axioms JsProof.Test262.SmSuperPrimitive.idOf
#print axioms JsProof.Test262.SmSuperPrimitive.selected
#print axioms JsProof.Test262.SmSuperPrimitive.named
#print axioms JsProof.Test262.SmSuperPrimitive.ready
#print axioms JsProof.Test262.SmSuperPrimitive.cell
#print axioms JsProof.Test262.SmSuperPrimitive.pool
#print axioms JsProof.Test262.SmSuperPrimitive.symbol
#print axioms JsProof.Test262.SmSuperPrimitive.Built
#print axioms JsProof.Test262.SmSuperPrimitive.built
#print axioms JsProof.Test262.SmSuperPrimitive.Stable
#print axioms JsProof.Test262.SmSuperPrimitive.stable
#print axioms JsProof.Test262.SmSuperPrimitive.step
#print axioms JsProof.Test262.SmSuperPrimitive.Stable.keep
#print axioms JsProof.Test262.SmSuperPrimitive.Constructed
#print axioms JsProof.Test262.SmSuperPrimitive.Stable.construct
#print axioms JsProof.Test262.SmSuperPrimitive.calls
#print axioms JsProof.Test262.SmSuperPrimitive.ops
#print axioms JsProof.Test262.SmSuperPrimitive.index
#print axioms JsProof.Test262.SmSuperPrimitive.Forward
#print axioms JsProof.Test262.SmSuperPrimitive.Stable.forward
#print axioms JsProof.Test262.SmSuperPrimitive.Stable.nullish
#print axioms JsProof.Test262.SmSuperPrimitive.inputValue
#print axioms JsProof.Test262.SmSuperPrimitive.ok
#print axioms JsProof.Test262.SmSuperPrimitive.Trace
#print axioms JsProof.Test262.SmSuperPrimitive.Trace.exact
#print axioms JsProof.Test262.SmSuperPrimitive.trace
#print axioms JsProof.Test262.SmSuperPrimitive.approved
#print axioms JsProof.Test262.SmSuperPrimitive.Runs
#print axioms JsProof.Test262.SmSuperPrimitive.approved_iff
#print axioms JsProof.Test262.SmSuperPrimitive.Pass
#print axioms JsProof.Test262.SmSuperPrimitive.verified
#print axioms JsProof.Test262.SmSuperPrimitive.Pass.replay
