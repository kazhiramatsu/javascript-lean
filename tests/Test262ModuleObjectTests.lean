import Test262Reflexivity
import Test262ModuleObject

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
namespace JsProof.Test262.ModuleObject.Control
open Modules (File)

def one (s : String) : List File := [⟨"./self.js",s⟩]
def forward (name value : String) :=
  one ("import * as ns from '" ++ name ++ "'; var nsTarget=new Proxy(ns,{});" ++
    "var nsProxy=new Proxy(nsTarget,{preventExtensions:" ++ value ++
    ",});assert(Reflect.preventExtensions(nsProxy));")
def staticName (n : String) :=
  one ("var className;export default class{static f=(className=this.name);}" ++
    "assert.sameValue(className,'" ++ n ++ "');")
def read (decl ref before expected : String) :=
  one ("class outer{" ++ decl ++ "=9;f(){var self=this;return " ++ before ++
    "class inner{g(){return self." ++ ref ++ ";}}}}" ++
    "var innerclass=new outer().f();var test=new innerclass().g();assert.sameValue(test," ++
    expected ++ ");")

theorem through_both : Pass (forward "./self.js" "undefined") := sound (by kernel_rfl)
theorem named : Pass (staticName "default") := sound (by kernel_rfl)
theorem nested : Pass (read "#value" "#value" "" "9") := sound (by kernel_rfl)
theorem pending : check (forward "./else.js" "undefined") = false := by kernel_rfl
theorem not_callable : check (forward "./self.js" "true") = false := by kernel_rfl
theorem anonymous : check (staticName "") = false := by kernel_rfl
theorem incorrect_value : check (read "#q" "#q" "" "8") = false := by kernel_rfl
theorem different : check (read "#ab" "#a" "" "9") = false := by kernel_rfl
theorem public_field : check (read "pub" "pub" "" "9") = false := by kernel_rfl
theorem split_field : check (read "# a" "# a" "" "9") = false := by kernel_rfl
theorem split_line : check (read "#\na" "#\na" "" "9") = false := by kernel_rfl
theorem forbidden : check (read "#constructor" "#constructor" "" "9") = false := by kernel_rfl
theorem line_return : check (read "#q" "#q" "/*\n*/" "9") = false := by kernel_rfl
theorem trailing : check (staticName "default" ++ one "") = false := by kernel_rfl

end JsProof.Test262.ModuleObject.Control

#print axioms JsProof.Test262.ModuleObject.Forward.trapless
#print axioms JsProof.Test262.ModuleObject.Forward.sound
#print axioms JsProof.Test262.ModuleObject.Forward.Delegates.result
#print axioms JsProof.Test262.ModuleObject.Forward.Delegates.run
#print axioms JsProof.Test262.ModuleObject.Forward.Delegates.unique
#print axioms JsProof.Test262.ModuleObject.Forward.outer
#print axioms JsProof.Test262.ModuleObject.Forward.inner
#print axioms JsProof.Test262.ModuleObject.Forward.distinct
#print axioms JsProof.Test262.ModuleObject.Forward.forwards
#print axioms JsProof.Test262.ModuleObject.Forward.verified
#print axioms JsProof.Test262.ModuleObject.Capture.install
#print axioms JsProof.Test262.ModuleObject.Capture.lookup_outer
#print axioms JsProof.Test262.ModuleObject.Capture.lookup_inner
#print axioms JsProof.Test262.ModuleObject.Capture.retained
#print axioms JsProof.Test262.ModuleObject.Capture.closes_over
#print axioms JsProof.Test262.ModuleObject.Capture.no_inner_brand
#print axioms JsProof.Test262.ModuleObject.Capture.ran
#print axioms JsProof.Test262.ModuleObject.DefaultClass.named_first
#print axioms JsProof.Test262.ModuleObject.DefaultClass.initializer
#print axioms JsProof.Test262.ModuleObject.DefaultClass.installed
#print axioms JsProof.Test262.ModuleObject.DefaultClass.observed
#print axioms JsProof.Test262.ModuleObject.DefaultClass.ran
#print axioms JsProof.Test262.ModuleObject.Read.parsed
#print axioms JsProof.Test262.ModuleObject.evaluated
#print axioms JsProof.Test262.ModuleObject.sound
#print axioms JsProof.Test262.ModuleObject.Forward.instantiated
#print axioms JsProof.Test262.ModuleObject.Forward.stored
#print axioms JsProof.Test262.ModuleObject.Control.through_both
#print axioms JsProof.Test262.ModuleObject.Control.named
#print axioms JsProof.Test262.ModuleObject.Control.nested
#print axioms JsProof.Test262.ModuleObject.Control.pending
#print axioms JsProof.Test262.ModuleObject.Control.not_callable
#print axioms JsProof.Test262.ModuleObject.Control.anonymous
#print axioms JsProof.Test262.ModuleObject.Control.incorrect_value
#print axioms JsProof.Test262.ModuleObject.Control.different
#print axioms JsProof.Test262.ModuleObject.Control.public_field
#print axioms JsProof.Test262.ModuleObject.Control.split_field
#print axioms JsProof.Test262.ModuleObject.Control.split_line
#print axioms JsProof.Test262.ModuleObject.Control.forbidden
#print axioms JsProof.Test262.ModuleObject.Control.line_return
#print axioms JsProof.Test262.ModuleObject.Control.trailing
