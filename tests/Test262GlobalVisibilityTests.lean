import Test262GlobalVisibility
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.GlobalVisibility.Tests

open JsProof.Values

def inspect (dynamic : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved dynamic)

example : Program.binding ⟨.script,true,[]⟩ true = .property (ascii "x") false := by kernel_rfl
example : Program.binding ⟨.direct [],true,[]⟩ false = .property (ascii "x") true := by kernel_rfl
example : Program.binding ⟨.direct [],true,[]⟩ true = .declarative := by kernel_rfl

def globals := ObjectAt ((Binding.property (ascii "x") true).declare
  (table (fun _ => 3) [ascii "NaN",ascii "Math"]))

def written := ((Objects.ForIn.run ((Binding.property (ascii "x") true).body 0
    [ascii "NaN",ascii "Math"]) 7 globals (Objects.ForIn.start 0)).map Prod.fst)
example : written = some [ascii "x"] := by kernel_rfl
example : Objects.ForIn.run ((Binding.property (ascii "x") true).body 0
    [ascii "x"]) 7 globals (Objects.ForIn.start 0) = none := by kernel_rfl

example : inspect false "if (Infinity === null) { throw new Test262Error(\"null branch\"); }if (TypeError === null) { throw new Test262Error(\"null branch\"); }" = some true := by kernel_rfl
example : inspect false "function test(){if (undefined === null) { throw new Test262Error(\"null branch\"); }}test();" = some true := by kernel_rfl
example : inspect false "for (var x in this) { if (x === 'NaN') { throw new Test262Error(\"null branch\"); } else if (x === 'Math') { throw new Test262Error(\"null branch\"); } else if (x === 'URIError') { throw new Test262Error(\"null branch\"); } }" = some true := by kernel_rfl
example : inspect true "var evalStr='//first\\n'+\"if (pa\" + \"rseFloat === null) { throw new Test262Error(\\\"null branch\\\"); };\" + '\\n'; eval(evalStr);" = some true := by kernel_rfl
example : inspect true "var evalStr='//first\\n'+\"for (v\" + \"ar x in this) { if (x === 'eval') { throw new Test262Error(\\\"null branch\\\"); } else if (x === 'Boolean') { throw new Test262Error(\\\"null branch\\\"); } }\" + '\\n'; eval(evalStr);" = some true := by kernel_rfl
example : inspect true "for (var x in this) { if (x === 'NaN') { throw new Test262Error(\"null branch\"); } else if (x === 'Math') { throw new Test262Error(\"null branch\"); } else if (x === 'URIError') { throw new Test262Error(\"null branch\"); } }" = some false := by kernel_rfl
example : inspect false "var evalStr='//first\\n'+\"if (pa\" + \"rseFloat === null) { throw new Test262Error(\\\"null branch\\\"); };\" + '\\n'; eval(evalStr);" = some false := by kernel_rfl
example : inspect false "if (x === null) { throw new Test262Error(\"null branch\"); }" = some false := by kernel_rfl
example : inspect false "if (unknown === null) { throw new Test262Error(\"null branch\"); }" = some false := by kernel_rfl
example : inspect false "if (test === null) { throw new Test262Error(\"null branch\"); }" = some false := by kernel_rfl
example : inspect false "if (arguments === null) { throw new Test262Error(\"null branch\"); }" = some false := by kernel_rfl
example : inspect true "var evalStr='//first\\n'+\"if (ev\" + \"alStr === null) { throw new Test262Error(\\\"null branch\\\"); }\" + '\\n'; eval(evalStr);" = some false := by kernel_rfl
example : inspect false "for (var x in this) { if (x === 'x') { throw new Test262Error(\"null branch\"); } }" = some false := by kernel_rfl
example : inspect false "for (var x in this) { if (x === '\\uD800') { throw new Test262Error(\"null branch\"); } }" = some false := by kernel_rfl
example : inspect false "for (var x in this) { if (x === 'NaN') { throw new Test262Error(\"null branch\"); } else if (x === 'notGlobal') { throw new Test262Error(\"null branch\"); } }" = some false := by kernel_rfl
example : inspect false "for (var q in this) { if (x === 'NaN') { throw new Test262Error(\"null branch\"); } else if (x === 'Math') { throw new Test262Error(\"null branch\"); } else if (x === 'URIError') { throw new Test262Error(\"null branch\"); } }" = none := by kernel_rfl
example : inspect false "if (Infinity == null) { throw new Test262Error(\"null branch\"); }if (TypeError === null) { throw new Test262Error(\"null branch\"); }" = none := by kernel_rfl
example : inspect false "if (Infinity === null) { throw /*\n*/ new Test262Error(\"null branch\"); }if (TypeError === null) { throw new Test262Error(\"null branch\"); }" = none := by kernel_rfl
example : inspect false "function test(){if (undefined === null) { throw new Test262Error(\"null branch\"); }}" = none := by kernel_rfl
example : inspect false "for (var x in this) { if (x === 'NaN') { throw new Test262Error(\"null branch\"); } if (x === 'Math') { throw new Test262Error(\"null branch\"); } else if (x === 'URIError') { throw new Test262Error(\"null branch\"); } }" = none := by kernel_rfl
example : inspect true "var evalStr='//first\\n'+\"for (v\" + \"ar x in this) { if (x === 'eval') { throw new Test262Error(\\\"null branch\\\"); } else if (x === 'Boolean') { throw new Test262Error(\\\"null branch\\\"); } }\" + '\\n'; eval(x);" = none := by kernel_rfl
example : inspect true "var evalStr='//first\\n'+\"for (v\" + \"ar x in this) { if (x === 'NaN') { throw new Test262Error(\\\"null branch\\\"); } else if (x === 'Math') { throw new Test262Error(\\\"null branch\\\"); } else if (x === 'URIError') { throw new Test262Error(\\\"null branch\\\"); } } x++;\" + '\\n'; eval(evalStr);" = none := by kernel_rfl
example : inspect true "var evalStr='//first\\n'+\"if (pa\" + \"rseFloat === null) { throw new Test262Error(\\\"null branch\\\"); };\" + '\\n'; eval(evalStr);eval(evalStr);" = none := by kernel_rfl
example : inspect true "var evalStr='//first\\n'+\"\\\"use s\" + \"trict\\\";for (var x in this) { if (x === 'NaN') { throw new Test262Error(\\\"null branch\\\"); } else if (x === 'Math') { throw new Test262Error(\\\"null branch\\\"); } else if (x === 'URIError') { throw new Test262Error(\\\"null branch\\\"); } }\" + '\\n'; eval(evalStr);" = none := by kernel_rfl
example : inspect true "var evalStr='//first\\n'+\"if (Na\" + \"N === null) {throw\\nnew Test262Error('oops');}\" + '\\n'; eval(evalStr);" = none := by kernel_rfl
example : inspect true "var evalStr='//first\\n'+\"for (v\" + \"ar x in this) { if (x === 'NaN') { throw new Test262Error(\\\"null branch\\\"); } else if (x === 'Math') { throw new Test262Error(\\\"null branch\\\"); } else if (x === 'URIError') { throw new Test262Error(\\\"null branch\\\"); } }//©\" + '\\n'; eval(evalStr);" = none := by kernel_rfl
example : inspect false "" = none := by kernel_rfl

end JsProof.Test262.GlobalVisibility.Tests

#print axioms JsProof.Test262.GlobalVisibility.Layout
#print axioms JsProof.Test262.GlobalVisibility.Layout.refl
#print axioms JsProof.Test262.GlobalVisibility.Layout.trans
#print axioms JsProof.Test262.GlobalVisibility.Layout.replace
#print axioms JsProof.Test262.GlobalVisibility.Layout.todo
#print axioms JsProof.Test262.GlobalVisibility.Layout.absent
#print axioms JsProof.Test262.GlobalVisibility.Layout.found
#print axioms JsProof.Test262.GlobalVisibility.Related
#print axioms JsProof.Test262.GlobalVisibility.Related.refl
#print axioms JsProof.Test262.GlobalVisibility.Related.trans
#print axioms JsProof.Test262.GlobalVisibility.Related.replace
#print axioms JsProof.Test262.GlobalVisibility.Related.step
#print axioms JsProof.Test262.GlobalVisibility.Sequence
#print axioms JsProof.Test262.GlobalVisibility.Sequence.latest
#print axioms JsProof.Test262.GlobalVisibility.transfer
#print axioms JsProof.Test262.GlobalVisibility.transfer_total
#print axioms JsProof.Test262.GlobalVisibility.Store
#print axioms JsProof.Test262.GlobalVisibility.Binding
#print axioms JsProof.Test262.GlobalVisibility.Binding.Bound
#print axioms JsProof.Test262.GlobalVisibility.Binding.assign
#print axioms JsProof.Test262.GlobalVisibility.Binding.Updated
#print axioms JsProof.Test262.GlobalVisibility.Binding.update
#print axioms JsProof.Test262.GlobalVisibility.passes
#print axioms JsProof.Test262.GlobalVisibility.no_match
#print axioms JsProof.Test262.GlobalVisibility.Binding.body
#print axioms JsProof.Test262.GlobalVisibility.Binding.Passed
#print axioms JsProof.Test262.GlobalVisibility.Binding.passed
#print axioms JsProof.Test262.GlobalVisibility.Hidden
#print axioms JsProof.Test262.GlobalVisibility.Loop
#print axioms JsProof.Test262.GlobalVisibility.completed
#print axioms JsProof.Test262.GlobalVisibility.complete_ordinary
#print axioms JsProof.Test262.GlobalVisibility.Loop.latest
#print axioms JsProof.Test262.GlobalVisibility.Loop.iterated
#print axioms JsProof.Test262.GlobalVisibility.ascii
#print axioms JsProof.Test262.GlobalVisibility.label
#print axioms JsProof.Test262.GlobalVisibility.Free
#print axioms JsProof.Test262.GlobalVisibility.identify
#print axioms JsProof.Test262.GlobalVisibility.Known
#print axioms JsProof.Test262.GlobalVisibility.valid
#print axioms JsProof.Test262.GlobalVisibility.valid_iff
#print axioms JsProof.Test262.GlobalVisibility.identified
#print axioms JsProof.Test262.GlobalVisibility.nonnull
#print axioms JsProof.Test262.GlobalVisibility.installed
#print axioms JsProof.Test262.GlobalVisibility.table
#print axioms JsProof.Test262.GlobalVisibility.table_plain
#print axioms JsProof.Test262.GlobalVisibility.table_contains
#print axioms JsProof.Test262.GlobalVisibility.table_fresh
#print axioms JsProof.Test262.GlobalVisibility.Installed
#print axioms JsProof.Test262.GlobalVisibility.Installed.hidden
#print axioms JsProof.Test262.GlobalVisibility.Readable
#print axioms JsProof.Test262.GlobalVisibility.Installed.read
#print axioms JsProof.Test262.GlobalVisibility.Frame
#print axioms JsProof.Test262.GlobalVisibility.Frame.dynamic
#print axioms JsProof.Test262.GlobalVisibility.Program
#print axioms JsProof.Test262.GlobalVisibility.ObjectAt
#print axioms JsProof.Test262.GlobalVisibility.varKey
#print axioms JsProof.Test262.GlobalVisibility.Frame.enter
#print axioms JsProof.Test262.GlobalVisibility.Setup
#print axioms JsProof.Test262.GlobalVisibility.Program.realm
#print axioms JsProof.Test262.GlobalVisibility.Program.host
#print axioms JsProof.Test262.GlobalVisibility.Program.binding
#print axioms JsProof.Test262.GlobalVisibility.Binding.declare
#print axioms JsProof.Test262.GlobalVisibility.Program.begin
#print axioms JsProof.Test262.GlobalVisibility.entered
#print axioms JsProof.Test262.GlobalVisibility.ordinary_start
#print axioms JsProof.Test262.GlobalVisibility.host_plain
#print axioms JsProof.Test262.GlobalVisibility.in_host
#print axioms JsProof.Test262.GlobalVisibility.initial
#print axioms JsProof.Test262.GlobalVisibility.bound
#print axioms JsProof.Test262.GlobalVisibility.ends
#print axioms JsProof.Test262.GlobalVisibility.local_unchanged
#print axioms JsProof.Test262.GlobalVisibility.Program.After
#print axioms JsProof.Test262.GlobalVisibility.after
#print axioms JsProof.Test262.GlobalVisibility.Checks
#print axioms JsProof.Test262.GlobalVisibility.Installed.checked
#print axioms JsProof.Test262.GlobalVisibility.Executes
#print axioms JsProof.Test262.GlobalVisibility.Program.supported
#print axioms JsProof.Test262.GlobalVisibility.approved
#print axioms JsProof.Test262.GlobalVisibility.Runs
#print axioms JsProof.Test262.GlobalVisibility.approved_iff
#print axioms JsProof.Test262.GlobalVisibility.Tokens
#print axioms JsProof.Test262.GlobalVisibility.lex
#print axioms JsProof.Test262.GlobalVisibility.take
#print axioms JsProof.Test262.GlobalVisibility.branch
#print axioms JsProof.Test262.GlobalVisibility.probe
#print axioms JsProof.Test262.GlobalVisibility.probes
#print axioms JsProof.Test262.GlobalVisibility.collect
#print axioms JsProof.Test262.GlobalVisibility.body
#print axioms JsProof.Test262.GlobalVisibility.strings
#print axioms JsProof.Test262.GlobalVisibility.evalSource
#print axioms JsProof.Test262.GlobalVisibility.decode
#print axioms JsProof.Test262.GlobalVisibility.direct
#print axioms JsProof.Test262.GlobalVisibility.declares
#print axioms JsProof.Test262.GlobalVisibility.prefixFrame
#print axioms JsProof.Test262.GlobalVisibility.unwrap
#print axioms JsProof.Test262.GlobalVisibility.parse
#print axioms JsProof.Test262.GlobalVisibility.opened
#print axioms JsProof.Test262.GlobalVisibility.precise_eval
#print axioms JsProof.Test262.GlobalVisibility.Pass
#print axioms JsProof.Test262.GlobalVisibility.verified
#print axioms JsProof.Test262.GlobalVisibility.Pass.replay
#print axioms JsProof.Test262.GlobalVisibility.Pass.evaluated
