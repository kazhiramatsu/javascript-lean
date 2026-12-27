import Test262Reflexivity
import Test262Module

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
set_option backward.match.sparseCases false
open JsProof.Test262.Modules
namespace JsProof.Test262.ModuleControls

def root : String := "./main.js"
def input (text : String) (more : List File := []) : List File :=
  ⟨root, text⟩ :: more

def status (fs : List File) : Option Status :=
  (table fs).bind (fun db => link db root)

-- Unknown, missing and malformed inputs cannot stand in for a link error.
theorem empty : checkGraph [] .resolution = false := by kernel_rfl
theorem noEntry : checkGraph [⟨"./a.json", "{bad} "⟩] .resolution = false := by kernel_rfl
theorem early : checkGraph (input "break;") .resolution = false := by kernel_rfl
theorem missing : status (input "import './a.js';") = none := by kernel_rfl
theorem unrecognized : status (input "import './a.js';" [⟨"./a.js", "if (a) b(); "⟩]) = none :=
  by kernel_rfl
theorem duplicate : status (input "import './a.js';" [⟨"./a.js", ""⟩, ⟨"./a.js", "break;"⟩]) = none :=
  by kernel_rfl
theorem scriptOnly : status (input "<!-- comment\nimport './a.js';" [⟨"./a.js", "break;"⟩]) = none :=
  by kernel_rfl
theorem duplicateAttribute : status (input "import './a.json' with { type: 'json', 'type': 'json' };"
    [⟨"./a.json", "{bad: 1}"⟩]) = none := by kernel_rfl
theorem badSyntax : status (input "import * as ns from './a.js';" [⟨"./a.js", "1++;"⟩]) =
    some (.invalid "./a.js" (.update false)) := by kernel_rfl
theorem deferSyntax : status (input "import defer * as ns from './a.js';" [⟨"./a.js", "break;"⟩]) =
    some (.invalid "./a.js" (.unlabeledBreak false)) := by kernel_rfl
theorem vendedJSON : status (input "import x from './a.json' with { type:'json' };"
    [⟨"./a.json", "{\"x\":2}"⟩]) = some .ready := by kernel_rfl
theorem namedJSON : status (input "import {x} from './a.json' with { type:'json' };"
    [⟨"./a.json", "{\"x\":2}"⟩]) = some (.missing ⟨"./a.json", "x"⟩) := by kernel_rfl
theorem invalidJSON : status (input "import './a.json' with { type:'json' };"
    [⟨"./a.json", "{x:2}"⟩]) = some (.invalid "./a.json" (.objectKey false)) := by kernel_rfl

def stars := "export * from './a.js'; export * from './b.js';"
def importX := "import {x} from './both.js';"
def fork (left right : String) (body : String := stars) : List File :=
  [⟨"./both.js", body⟩, ⟨"./a.js", left⟩, ⟨"./b.js", right⟩]

def twoOwners := fork "export const x = 1;" "export const x = 1;"
theorem collision : status (input importX twoOwners) =
    some (.ambiguous ⟨"./both.js", "x"⟩) := by kernel_rfl
theorem unused : status (input "import './both.js';" twoOwners) = some .ready := by kernel_rfl
theorem same : status (input importX
    (fork "export * from './b.js';" "export const x = 1;")) = some .ready := by kernel_rfl
theorem explicit : status (input importX
    (fork "export const x = 1;" "export const x = 2;" (stars ++ "export {x} from './a.js';"))) =
    some .ready := by kernel_rfl
theorem noDefault : status (input "import x from './both.js';"
    (fork "export default 0;" "")) = some (.missing ⟨"./both.js", "default"⟩) := by kernel_rfl
theorem cycleWithoutBinding :
    checkGraph (input "export {x} from './a.js';" [⟨"./a.js", "export {x} from './main.js';"⟩])
      .resolution = true := by kernel_rfl
theorem simpleCycle : status (input "import './a.js';" [⟨"./a.js", "import './main.js';"⟩]) =
    some .ready := by kernel_rfl
theorem mjsDependency : status (input "import {x} from './a.mjs';"
    [⟨"./a.mjs", "export const x = 1;"⟩]) = some .ready := by kernel_rfl
theorem mjsCycle : status (input "import './a.mjs';"
    [⟨"./a.mjs", "import './main.js';"⟩]) = some .ready := by kernel_rfl
theorem mjsRoot : (table [⟨"./root.mjs", "import './a.js';"⟩, ⟨"./a.js", ""⟩]).bind
    (fun db => link db "./root.mjs") = some .ready := by kernel_rfl
theorem mjsWrongType : status (input "import './a.mjs' with { type: 'json' };"
    [⟨"./a.mjs", ""⟩]) = none := by kernel_rfl
theorem cjsUnmodeled : status (input "import './a.cjs';" [⟨"./a.cjs", ""⟩]) = none :=
  by kernel_rfl
theorem escapingPath : status (input "import '../a.mjs';" [⟨"../a.mjs", ""⟩]) = none :=
  by kernel_rfl
theorem nameButNoBinding : status (input "export {x};") = none := by kernel_rfl

def abruptGraph := input "import './a.js';import './b.js';throw new RangeError();"
  [⟨"./a.js", "throw new TypeError();"⟩, ⟨"./b.js", "throw new ReferenceError();"⟩]
theorem first : checkGraph abruptGraph (.runtime .typeError) = true := by kernel_rfl
theorem later : checkGraph abruptGraph (.runtime .reference) = false := by kernel_rfl
theorem wrongPhase : checkGraph abruptGraph .resolution = false := by kernel_rfl
theorem beforeEval : checkGraph (input (importX ++ "throw new TypeError();") twoOwners)
    (.runtime .typeError) = false := by kernel_rfl
theorem unresolvable : checkGraph (input "export default absent;") (.runtime .reference) = true :=
  by kernel_rfl
theorem shadowed : checkGraph (input "const TypeError = 1; throw new TypeError();")
    (.runtime .typeError) = false := by kernel_rfl
theorem deferredFailure : checkGraph (input "await import('./a.js');throw new TypeError();"
    [⟨"./a.js", "await Promise.reject(new RangeError());"⟩]) (.runtime .range) = true :=
  by kernel_rfl
theorem missingImport : checkGraph (input "await import('./a.js');throw new TypeError();")
    (.runtime .typeError) = false := by kernel_rfl
theorem pending : checkGraph (input "$DONOTEVALUATE(); throw new ReferenceError();")
    (.runtime .reference) = false := by kernel_rfl
theorem order : execute (fun _ => none) [.start root, .awaitResult none, .awaitThen .range, .blocked] =
    some ⟨[.started root, .reaction .resume, .reaction (.callback 1 .range),
      .reaction (.assimilate 1 2), .reaction (.forward 1), .reaction .resume], some .range⟩ :=
  by kernel_rfl

end JsProof.Test262.ModuleControls

#print axioms JsProof.Test262.Modules.Site.excluded
#print axioms JsProof.Test262.Modules.tokenized
#print axioms JsProof.Test262.Modules.assembled_source
#print axioms JsProof.Test262.Modules.table_source
#print axioms JsProof.Test262.Modules.invalid_dependency
#print axioms JsProof.Test262.Modules.load_sound
#print axioms JsProof.Test262.Modules.Loads.stable
#print axioms JsProof.Test262.Modules.Loads.unique
#print axioms JsProof.Test262.Modules.Loads.failed_lookup
#print axioms JsProof.Test262.Modules.Loads.failed_condition
#print axioms JsProof.Test262.Modules.same_binding
#print axioms JsProof.Test262.Modules.collision
#print axioms JsProof.Test262.Modules.merge_comm
#print axioms JsProof.Test262.Modules.absent_left
#print axioms JsProof.Test262.Modules.absent_right
#print axioms JsProof.Test262.Modules.ambiguous_left
#print axioms JsProof.Test262.Modules.ambiguous_right
#print axioms JsProof.Test262.Modules.merge_assoc
#print axioms JsProof.Test262.Modules.resolve_sound
#print axioms JsProof.Test262.Modules.Resolves.stable
#print axioms JsProof.Test262.Modules.Resolves.unique
#print axioms JsProof.Test262.Modules.resolves_iff
#print axioms JsProof.Test262.Modules.default_excluded
#print axioms JsProof.Test262.Modules.cycle_absent
#print axioms JsProof.Test262.Modules.check_sound
#print axioms JsProof.Test262.Modules.Checks.unique
#print axioms JsProof.Test262.Modules.Checks.satisfied
#print axioms JsProof.Test262.Modules.link_sound
#print axioms JsProof.Test262.Modules.Links.unique
#print axioms JsProof.Test262.Modules.Links.entry_parsed
#print axioms JsProof.Test262.Modules.Links.failure_excludes_ready
#print axioms JsProof.Test262.Modules.Await.pump_sound
#print axioms JsProof.Test262.Modules.Await.Resumes.unique
#print axioms JsProof.Test262.Modules.Await.wait_sound
#print axioms JsProof.Test262.Modules.Await.fulfilled
#print axioms JsProof.Test262.Modules.Await.rejected
#print axioms JsProof.Test262.Modules.Await.reaction_order
#print axioms JsProof.Test262.Modules.Await.insufficient
#print axioms JsProof.Test262.Modules.Executes.run
#print axioms JsProof.Test262.Modules.execute_iff
#print axioms JsProof.Test262.Modules.Executes.unique
#print axioms JsProof.Test262.Modules.first_failure
#print axioms JsProof.Test262.Modules.awaited_failure
#print axioms JsProof.Test262.Modules.dynamic_rejection
#print axioms JsProof.Test262.Modules.imported
#print axioms JsProof.Test262.Modules.outcome_sound
#print axioms JsProof.Test262.Modules.Outcome.unique
#print axioms JsProof.Test262.Modules.sound
#print axioms JsProof.Test262.Modules.Pass.unique
#print axioms JsProof.Test262.Modules.phase_exclusion
#print axioms JsProof.Test262.Modules.Pass.entry_valid
#print axioms JsProof.Test262.ModuleControls.empty
#print axioms JsProof.Test262.ModuleControls.noEntry
#print axioms JsProof.Test262.ModuleControls.early
#print axioms JsProof.Test262.ModuleControls.missing
#print axioms JsProof.Test262.ModuleControls.unrecognized
#print axioms JsProof.Test262.ModuleControls.duplicate
#print axioms JsProof.Test262.ModuleControls.scriptOnly
#print axioms JsProof.Test262.ModuleControls.duplicateAttribute
#print axioms JsProof.Test262.ModuleControls.badSyntax
#print axioms JsProof.Test262.ModuleControls.deferSyntax
#print axioms JsProof.Test262.ModuleControls.vendedJSON
#print axioms JsProof.Test262.ModuleControls.namedJSON
#print axioms JsProof.Test262.ModuleControls.invalidJSON
#print axioms JsProof.Test262.ModuleControls.collision
#print axioms JsProof.Test262.ModuleControls.unused
#print axioms JsProof.Test262.ModuleControls.same
#print axioms JsProof.Test262.ModuleControls.explicit
#print axioms JsProof.Test262.ModuleControls.noDefault
#print axioms JsProof.Test262.ModuleControls.cycleWithoutBinding
#print axioms JsProof.Test262.ModuleControls.simpleCycle
#print axioms JsProof.Test262.ModuleControls.mjsDependency
#print axioms JsProof.Test262.ModuleControls.mjsCycle
#print axioms JsProof.Test262.ModuleControls.mjsRoot
#print axioms JsProof.Test262.ModuleControls.mjsWrongType
#print axioms JsProof.Test262.ModuleControls.cjsUnmodeled
#print axioms JsProof.Test262.ModuleControls.escapingPath
#print axioms JsProof.Test262.ModuleControls.nameButNoBinding
#print axioms JsProof.Test262.ModuleControls.first
#print axioms JsProof.Test262.ModuleControls.later
#print axioms JsProof.Test262.ModuleControls.wrongPhase
#print axioms JsProof.Test262.ModuleControls.beforeEval
#print axioms JsProof.Test262.ModuleControls.unresolvable
#print axioms JsProof.Test262.ModuleControls.shadowed
#print axioms JsProof.Test262.ModuleControls.deferredFailure
#print axioms JsProof.Test262.ModuleControls.missingImport
#print axioms JsProof.Test262.ModuleControls.pending
#print axioms JsProof.Test262.ModuleControls.order
