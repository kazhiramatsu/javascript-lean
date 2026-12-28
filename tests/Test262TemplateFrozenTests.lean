import Test262TemplateFrozen
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.TemplateFrozen.Tests


open GeneratorMeta (ascii)
def accepts (m : Mode) (s : String) : Bool :=
  match lex s with
  | .ok ts => match read m ts with
    | some p => check p
    | none => false
  | .error _ => false




def capture := "var templateObject=null;var threwError=false;" ++
  "(function(parameter){templateObject=parameter;})`test`;assert(templateObject!==null);"

def raw := "assert(templateObject.raw!==undefined);"
def write := "templateObject.test262Prop=true;"
def writeRaw := "templateObject.raw.test262Prop=true;"
def checkThrow (s : String) := "assert.throws(TypeError,function(){" ++ s ++ "});"
def strictCase := capture ++ checkThrow write ++ raw ++ checkThrow writeRaw
def sloppyCase := capture ++ write ++ "assert.sameValue(templateObject.test262Prop,undefined);" ++
  writeRaw ++ "assert.sameValue(templateObject.raw.test262Prop,undefined);" ++ raw

def probe (extra name enum : String) :=
  "verifyProperty(templateObject"++extra++",'"++name++"',{enumerable:"++enum++
    ",writable:false,configurable:false,});"
def propertyCase (flag : String) :=
  "var templateObject\nfunction tag(parameter){templateObject=parameter;}tag`x${2}y`;" ++
  "assert(Array.isArray(templateObject.raw));" ++ probe "" "raw" "false" ++
  "assert(Array.isArray(templateObject));" ++ probe "" "0" flag ++ probe "" "length" "false" ++
  probe ".raw" "0" "true" ++ probe ".raw" "length" "false"

theorem frozenStrict : accepts .strict strictCase = true := by kernel_rfl
theorem frozenSloppy : accepts .sloppy sloppyCase = true := by kernel_rfl
theorem descriptors : accepts .both (propertyCase "true") = true := by kernel_rfl
theorem reversed : accepts .both (propertyCase "false") = false := by kernel_rfl

theorem wrongMode : accepts .sloppy strictCase = false := by kernel_rfl
theorem propertyHelpersOnly : accepts .strict (propertyCase "true") = false := by kernel_rfl
theorem truncated : accepts .strict (capture ++ checkThrow write ++ raw) = false := by kernel_rfl

def inheritedSetter : ArrowBindings.Store :=
  ⟨[{prototype := some 1,extensible := false},
    {properties := [(prop,.accessor none (some 2) false false)]}],()⟩

theorem blocksSetter : missing inheritedSetter 0 prop 2 = none := by kernel_rfl
theorem outOfFuel : missing inheritedSetter 0 prop 1 = none := by kernel_rfl


end JsProof.Test262.TemplateFrozen.Tests

#print axioms JsProof.Test262.TemplateFrozen.prop
#print axioms JsProof.Test262.TemplateFrozen.value
#print axioms JsProof.Test262.TemplateFrozen.complete
#print axioms JsProof.Test262.TemplateFrozen.assignTo
#print axioms JsProof.Test262.TemplateFrozen.strictResultAgrees
#print axioms JsProof.Test262.TemplateFrozen.Missing
#print axioms JsProof.Test262.TemplateFrozen.missing
#print axioms JsProof.Test262.TemplateFrozen.missing_iff
#print axioms JsProof.Test262.TemplateFrozen.Missing.failed
#print axioms JsProof.Test262.TemplateFrozen.Missing.unchanged
#print axioms JsProof.Test262.TemplateFrozen.inherited
#print axioms JsProof.Test262.TemplateFrozen.Probe.Flags
#print axioms JsProof.Test262.TemplateFrozen.Probe.Check
#print axioms JsProof.Test262.TemplateFrozen.Probe.Check.id
#print axioms JsProof.Test262.TemplateFrozen.Probe.trial
#print axioms JsProof.Test262.TemplateFrozen.Probe.probe
#print axioms JsProof.Test262.TemplateFrozen.Probe.Verified
#print axioms JsProof.Test262.TemplateFrozen.Probe.probe_iff
#print axioms JsProof.Test262.TemplateFrozen.Probe.enumeration
#print axioms JsProof.Test262.TemplateFrozen.Probe.Verified.operations
#print axioms JsProof.Test262.TemplateFrozen.Probe.all
#print axioms JsProof.Test262.TemplateFrozen.Probe.all_iff
#print axioms JsProof.Test262.TemplateFrozen.Mode
#print axioms JsProof.Test262.TemplateFrozen.Program
#print axioms JsProof.Test262.TemplateFrozen.Program.mode
#print axioms JsProof.Test262.TemplateFrozen.Program.body
#print axioms JsProof.Test262.TemplateFrozen.Program.tag
#print axioms JsProof.Test262.TemplateFrozen.initial
#print axioms JsProof.Test262.TemplateFrozen.ready
#print axioms JsProof.Test262.TemplateFrozen.vars
#print axioms JsProof.Test262.TemplateFrozen.noVars
#print axioms JsProof.Test262.TemplateFrozen.Event
#print axioms JsProof.Test262.TemplateFrozen.verify
#print axioms JsProof.Test262.TemplateFrozen.Seen
#print axioms JsProof.Test262.TemplateFrozen.verify_iff
#print axioms JsProof.Test262.TemplateFrozen.site
#print axioms JsProof.Test262.TemplateFrozen.execute
#print axioms JsProof.Test262.TemplateFrozen.Run
#print axioms JsProof.Test262.TemplateFrozen.Effects
#print axioms JsProof.Test262.TemplateFrozen.execute_iff
#print axioms JsProof.Test262.TemplateFrozen.Run.arrays
#print axioms JsProof.Test262.TemplateFrozen.WriteReturns
#print axioms JsProof.Test262.TemplateFrozen.Missing.result
#print axioms JsProof.Test262.TemplateFrozen.Run.attempts
#print axioms JsProof.Test262.TemplateFrozen.Run.sloppy
#print axioms JsProof.Test262.TemplateFrozen.Run.strict
#print axioms JsProof.Test262.TemplateFrozen.Run.checked
#print axioms JsProof.Test262.TemplateFrozen.lex
#print axioms JsProof.Test262.TemplateFrozen.Read.receiver
#print axioms JsProof.Test262.TemplateFrozen.Read.writes
#print axioms JsProof.Test262.TemplateFrozen.Read.denied
#print axioms JsProof.Test262.TemplateFrozen.Read.readback
#print axioms JsProof.Test262.TemplateFrozen.Read.present
#print axioms JsProof.Test262.TemplateFrozen.Read.save
#print axioms JsProof.Test262.TemplateFrozen.Read.add
#print axioms JsProof.Test262.TemplateFrozen.Read.isArray
#print axioms JsProof.Test262.TemplateFrozen.Read.flag
#print axioms JsProof.Test262.TemplateFrozen.Read.verify
#print axioms JsProof.Test262.TemplateFrozen.Read.descriptors
#print axioms JsProof.Test262.TemplateFrozen.grammar
#print axioms JsProof.Test262.TemplateFrozen.check
#print axioms JsProof.Test262.TemplateFrozen.check_iff
#print axioms JsProof.Test262.TemplateFrozen.read
#print axioms JsProof.Test262.TemplateFrozen.read_iff
#print axioms JsProof.Test262.TemplateFrozen.Pass
#print axioms JsProof.Test262.TemplateFrozen.pass
#print axioms JsProof.Test262.TemplateFrozen.pass_both
#print axioms JsProof.Test262.TemplateFrozen.replay
#print axioms JsProof.Test262.TemplateFrozen.Tests.frozenStrict
#print axioms JsProof.Test262.TemplateFrozen.Tests.frozenSloppy
#print axioms JsProof.Test262.TemplateFrozen.Tests.descriptors
#print axioms JsProof.Test262.TemplateFrozen.Tests.reversed
#print axioms JsProof.Test262.TemplateFrozen.Tests.wrongMode
#print axioms JsProof.Test262.TemplateFrozen.Tests.propertyHelpersOnly
#print axioms JsProof.Test262.TemplateFrozen.Tests.truncated
#print axioms JsProof.Test262.TemplateFrozen.Tests.blocksSetter
#print axioms JsProof.Test262.TemplateFrozen.Tests.outOfFuel
