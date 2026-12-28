import Test262AnnexConflict
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AnnexConflict.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false

def pre (ctor value : String) :=
  "assert.throws(" ++ ctor ++ ",function(){f;},\"read\");" ++
  "assert.sameValue(typeof f,\"" ++ value ++ "\");"
def probes := pre "ReferenceError" "undefined"
def script (code : String) :=
  probes ++ "(0,eval)('" ++ code ++ "');" ++ probes

def inner (code : String) :=
  "(function(){eval('" ++ probes ++ "'+'" ++ code ++ "'+'" ++ probes ++ "');}());"
def declareF := "if(true)function f(){}else function _f(){}"
def blockF := "{function f(){}}"

theorem iteration :
    accepted (script ("for(let f of [0]){" ++ declareF ++ "}")) = true := by kernel_rfl
theorem caught_pattern :
    accepted (inner ("try{throw {};}catch({f}){" ++ blockF ++ "}")) = true := by kernel_rfl

theorem enumeration :
    accepted (inner ("for(let f in {key:0}){" ++ blockF ++ "}")) = true := by kernel_rfl
theorem counted :
    accepted (script ("for(let f;;){" ++ declareF ++ "break;}")) = true := by kernel_rfl
theorem block :
    accepted (inner ("{let f=45;" ++ blockF ++ "}")) = true := by kernel_rfl
theorem switch_guard :
    accepted (inner ("switch(0){default:let f;" ++ declareF ++ "}")) = true :=
  by kernel_rfl
theorem other_error :
    accepted (pre "TypeError" "undefined" ++ "eval('{let f=7;{function f(){}}}');" ++
      probes) = false := by kernel_rfl
theorem wrong_type :
    accepted (pre "ReferenceError" "function" ++ "eval('{let f=7;{function f(){}}}');" ++
      probes) = false := by kernel_rfl
theorem simple_catch :
    accepted (inner ("try{throw {};}catch(f){" ++ blockF ++ "}")) = false := by kernel_rfl
theorem nonterminating :
    accepted (inner ("for(let f;;){" ++ blockF ++ "}")) = false := by kernel_rfl
theorem missing_entry :
    accepted (script ("for(let f of []){" ++ blockF ++ "}")) = false := by kernel_rfl
theorem different_name :
    accepted (inner ("{let g=2;" ++ blockF ++ "}")) = false := by kernel_rfl
theorem trailing :
    accepted (inner ("{let f=2;" ++ blockF ++ "}x();")) = false := by kernel_rfl
theorem strict_banned (src : String) : ¬Pass true src := no_strict src

end JsProof.Test262.AnnexConflict.Tests

#print axioms JsProof.Test262.AnnexConflict.Boundary
#print axioms JsProof.Test262.AnnexConflict.Fence
#print axioms JsProof.Test262.AnnexConflict.Boundary.constrains
#print axioms JsProof.Test262.AnnexConflict.rejects
#print axioms JsProof.Test262.AnnexConflict.permitted
#print axioms JsProof.Test262.AnnexConflict.Conflict
#print axioms JsProof.Test262.AnnexConflict.permitted_iff
#print axioms JsProof.Test262.AnnexConflict.aliases
#print axioms JsProof.Test262.AnnexConflict.aliases_iff
#print axioms JsProof.Test262.AnnexConflict.pattern_blocks
#print axioms JsProof.Test262.AnnexConflict.simple_passes
#print axioms JsProof.Test262.AnnexConflict.alternate
#print axioms JsProof.Test262.AnnexConflict.start
#print axioms JsProof.Test262.AnnexConflict.prepared
#print axioms JsProof.Test262.AnnexConflict.Site
#print axioms JsProof.Test262.AnnexConflict.Site.boundary
#print axioms JsProof.Test262.AnnexConflict.constrained
#print axioms JsProof.Test262.AnnexConflict.Site.binding
#print axioms JsProof.Test262.AnnexConflict.Inner
#print axioms JsProof.Test262.AnnexConflict.shadow
#print axioms JsProof.Test262.AnnexConflict.leave
#print axioms JsProof.Test262.AnnexConflict.after
#print axioms JsProof.Test262.AnnexConflict.shadowed
#print axioms JsProof.Test262.AnnexConflict.lexicalBody
#print axioms JsProof.Test262.AnnexConflict.lexical_step
#print axioms JsProof.Test262.AnnexConflict.exposed
#print axioms JsProof.Test262.AnnexConflict.Missing
#print axioms JsProof.Test262.AnnexConflict.fresh
#print axioms JsProof.Test262.AnnexConflict.unbound
#print axioms JsProof.Test262.AnnexConflict.remains
#print axioms JsProof.Test262.AnnexConflict.object
#print axioms JsProof.Test262.AnnexConflict.singleton
#print axioms JsProof.Test262.AnnexConflict.list
#print axioms JsProof.Test262.AnnexConflict.loop
#print axioms JsProof.Test262.AnnexConflict.stopped
#print axioms JsProof.Test262.AnnexConflict.handler
#print axioms JsProof.Test262.AnnexConflict.destructured
#print axioms JsProof.Test262.AnnexConflict.caught
#print axioms JsProof.Test262.AnnexConflict.ScopeExecution
#print axioms JsProof.Test262.AnnexConflict.reached
#print axioms JsProof.Test262.AnnexConflict.ScopeExecution.final
#print axioms JsProof.Test262.AnnexConflict.Position
#print axioms JsProof.Test262.AnnexConflict.Probes
#print axioms JsProof.Test262.AnnexConflict.Case
#print axioms JsProof.Test262.AnnexConflict.Program
#print axioms JsProof.Test262.AnnexConflict.ready
#print axioms JsProof.Test262.AnnexConflict.restore
#print axioms JsProof.Test262.AnnexConflict.first
#print axioms JsProof.Test262.AnnexConflict.last
#print axioms JsProof.Test262.AnnexConflict.first_missing
#print axioms JsProof.Test262.AnnexConflict.last_missing
#print axioms JsProof.Test262.AnnexConflict.absenceResult
#print axioms JsProof.Test262.AnnexConflict.Pair
#print axioms JsProof.Test262.AnnexConflict.pair_iff
#print axioms JsProof.Test262.AnnexConflict.check
#print axioms JsProof.Test262.AnnexConflict.Observed
#print axioms JsProof.Test262.AnnexConflict.check_iff
#print axioms JsProof.Test262.AnnexConflict.rescan
#print axioms JsProof.Test262.AnnexConflict.Recovered
#print axioms JsProof.Test262.AnnexConflict.rescan_sound
#print axioms JsProof.Test262.AnnexConflict.textArgument
#print axioms JsProof.Test262.AnnexConflict.Decoded
#print axioms JsProof.Test262.AnnexConflict.text_sound
#print axioms JsProof.Test262.AnnexConflict.wrapper
#print axioms JsProof.Test262.AnnexConflict.pair
#print axioms JsProof.Test262.AnnexConflict.head
#print axioms JsProof.Test262.AnnexConflict.conflict
#print axioms JsProof.Test262.AnnexConflict.inside
#print axioms JsProof.Test262.AnnexConflict.Source
#print axioms JsProof.Test262.AnnexConflict.source
#print axioms JsProof.Test262.AnnexConflict.fromSource
#print axioms JsProof.Test262.AnnexConflict.parse
#print axioms JsProof.Test262.AnnexConflict.Linked
#print axioms JsProof.Test262.AnnexConflict.linked
#print axioms JsProof.Test262.AnnexConflict.lex
#print axioms JsProof.Test262.AnnexConflict.Pass
#print axioms JsProof.Test262.AnnexConflict.pass_sloppy
#print axioms JsProof.Test262.AnnexConflict.replay
#print axioms JsProof.Test262.AnnexConflict.no_strict
#print axioms JsProof.Test262.AnnexConflict.Pass.argument
#print axioms JsProof.Test262.AnnexConflict.Tests.iteration
#print axioms JsProof.Test262.AnnexConflict.Tests.caught_pattern
#print axioms JsProof.Test262.AnnexConflict.Tests.enumeration
#print axioms JsProof.Test262.AnnexConflict.Tests.counted
#print axioms JsProof.Test262.AnnexConflict.Tests.block
#print axioms JsProof.Test262.AnnexConflict.Tests.switch_guard
#print axioms JsProof.Test262.AnnexConflict.Tests.other_error
#print axioms JsProof.Test262.AnnexConflict.Tests.wrong_type
#print axioms JsProof.Test262.AnnexConflict.Tests.simple_catch
#print axioms JsProof.Test262.AnnexConflict.Tests.nonterminating
#print axioms JsProof.Test262.AnnexConflict.Tests.missing_entry
#print axioms JsProof.Test262.AnnexConflict.Tests.different_name
#print axioms JsProof.Test262.AnnexConflict.Tests.trailing
#print axioms JsProof.Test262.AnnexConflict.Tests.strict_banned
