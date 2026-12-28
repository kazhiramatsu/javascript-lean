import Test262TemplateCache
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.TemplateCache.Tests


open GeneratorMeta (ascii)
def accepts (dynamic : Bool) (s : String) : Bool :=
  match lex s with
  | .ok ts => match parse dynamic ts with
    | some p => check p
    | none => false
  | .error _ => false



def fn := "function tag(templateObject){previousObject=templateObject;}"
def start := fn ++ "var a=1;var firstObject=null;var previousObject=null;"
def saveSlots := "firstObject=previousObject;assert(firstObject!==null);previousObject=null;"
def same := "assert.sameValue(previousObject,firstObject);"
def diff := "assert.notSameValue(previousObject,firstObject);"
def one := start ++ "tag`${a}`;" ++ saveSlots
def factory := start ++ "function factory(){return function(){tag`A`;}}" ++
  "factory()();" ++ saveSlots ++ "factory()();"
def evalCall := "eval('tag`${a}`');"
def ctor := "(new Function('tag','a','b','return tag`${b}`;'))(tag,1,2);"

theorem closures : accepts false (factory ++ same) = true := by kernel_rfl
theorem recompiled : accepts true (one ++ evalCall ++ diff) = true := by kernel_rfl
theorem formals : accepts true (one ++ ctor ++ diff) = true := by kernel_rfl
theorem same_text : accepts false (one ++ "tag`${a}`;" ++ diff) = true := by kernel_rfl

def plain := "var previousObject=null;var firstObject=null;" ++ fn ++
    "tag`\\u0061`;assert(previousObject!==null);firstObject=previousObject;" ++
    "previousObject=null;tag`a`;assert(previousObject!==null);assert(firstObject!==previousObject);"

theorem two_cooked_equal : accepts false plain = true := by kernel_rfl

theorem no_dynamic : accepts false (one ++ evalCall ++ diff) = false := by kernel_rfl
theorem no_upgrade : accepts true (factory ++ same) = false := by kernel_rfl
theorem no_source_reuse : accepts true (one ++ evalCall ++ same) = false := by kernel_rfl
theorem no_closure_key : accepts false (factory ++ diff) = false := by kernel_rfl
theorem no_shadowing : accepts false (one ++ "tag`${b}`;" ++ diff) = false := by kernel_rfl

theorem no_extra_eval :
    accepts true (one ++ "eval('tag`${a}`;a=3;');" ++ diff) = false := by kernel_rfl

theorem no_extra_closure :
    accepts true (one ++ "(new Function('tag','a','b','return tag`${b}`;a=3;'))(tag,1,2);" ++ diff) =
      false := by kernel_rfl

theorem no_fragmented_operator :
    accepts false (start ++ "tag`a`;firstObject=previousObject;assert(firstObject ! == null);" ++
    "previousObject=null;tag`a`;" ++ diff) = false := by kernel_rfl


end JsProof.Test262.TemplateCache.Tests

#print axioms JsProof.Test262.TemplateCache.Apart
#print axioms JsProof.Test262.TemplateCache.Apart.reverse
#print axioms JsProof.Test262.TemplateCache.Coherent
#print axioms JsProof.Test262.TemplateCache.empty
#print axioms JsProof.Test262.TemplateCache.Advance
#print axioms JsProof.Test262.TemplateCache.Advance.refl
#print axioms JsProof.Test262.TemplateCache.Advance.trans
#print axioms JsProof.Test262.TemplateCache.preserves_live
#print axioms JsProof.Test262.TemplateCache.preserved_map
#print axioms JsProof.Test262.TemplateCache.grows
#print axioms JsProof.Test262.TemplateCache.distinct_old
#print axioms JsProof.Test262.TemplateCache.advance
#print axioms JsProof.Test262.TemplateCache.identity
#print axioms JsProof.Test262.TemplateCache.Scanner.distinct
#print axioms JsProof.Test262.TemplateCache.Scanner.less
#print axioms JsProof.Test262.TemplateCache.Scanner.ordinary
#print axioms JsProof.Test262.TemplateCache.Scanner.scan
#print axioms JsProof.Test262.TemplateCache.Scanner.Scanned
#print axioms JsProof.Test262.TemplateCache.Scanner.scan_sound
#print axioms JsProof.Test262.TemplateCache.lex
#print axioms JsProof.Test262.TemplateCache.scanned
#print axioms JsProof.Test262.TemplateCache.scriptText
#print axioms JsProof.Test262.TemplateCache.Parsed
#print axioms JsProof.Test262.TemplateCache.parsed
#print axioms JsProof.Test262.TemplateCache.Invoke.Arg
#print axioms JsProof.Test262.TemplateCache.Invoke.Code
#print axioms JsProof.Test262.TemplateCache.Invoke.Env
#print axioms JsProof.Test262.TemplateCache.Invoke.lookup
#print axioms JsProof.Test262.TemplateCache.Invoke.values
#print axioms JsProof.Test262.TemplateCache.Invoke.Read
#print axioms JsProof.Test262.TemplateCache.Invoke.evaluated
#print axioms JsProof.Test262.TemplateCache.Invoke.Result
#print axioms JsProof.Test262.TemplateCache.Invoke.Result.actual
#print axioms JsProof.Test262.TemplateCache.Invoke.invoke
#print axioms JsProof.Test262.TemplateCache.Invoke.Called
#print axioms JsProof.Test262.TemplateCache.Invoke.invoke_iff
#print axioms JsProof.Test262.TemplateCache.Invoke.Called.parameters
#print axioms JsProof.Test262.TemplateCache.Invoke.closure
#print axioms JsProof.Test262.TemplateCache.Invoke.allocated
#print axioms JsProof.Test262.TemplateCache.Globals
#print axioms JsProof.Test262.TemplateCache.Caller
#print axioms JsProof.Test262.TemplateCache.Later
#print axioms JsProof.Test262.TemplateCache.Program
#print axioms JsProof.Test262.TemplateCache.Later.dynamic
#print axioms JsProof.Test262.TemplateCache.original
#print axioms JsProof.Test262.TemplateCache.duplicate
#print axioms JsProof.Test262.TemplateCache.compiled
#print axioms JsProof.Test262.TemplateCache.Later.location
#print axioms JsProof.Test262.TemplateCache.Later.reused
#print axioms JsProof.Test262.TemplateCache.same_node
#print axioms JsProof.Test262.TemplateCache.Read.arg
#print axioms JsProof.Test262.TemplateCache.Read.tag
#print axioms JsProof.Test262.TemplateCache.Read.returned
#print axioms JsProof.Test262.TemplateCache.Program.following
#print axioms JsProof.Test262.TemplateCache.Next
#print axioms JsProof.Test262.TemplateCache.following_iff
#print axioms JsProof.Test262.TemplateCache.dynamicEnv
#print axioms JsProof.Test262.TemplateCache.dynamic_slots
#print axioms JsProof.Test262.TemplateCache.global
#print axioms JsProof.Test262.TemplateCache.assign
#print axioms JsProof.Test262.TemplateCache.Globals.names
#print axioms JsProof.Test262.TemplateCache.Globals.run
#print axioms JsProof.Test262.TemplateCache.Caller.binding
#print axioms JsProof.Test262.TemplateCache.declarations
#print axioms JsProof.Test262.TemplateCache.nulls
#print axioms JsProof.Test262.TemplateCache.Start
#print axioms JsProof.Test262.TemplateCache.prepare
#print axioms JsProof.Test262.TemplateCache.activate
#print axioms JsProof.Test262.TemplateCache.activate_preserves
#print axioms JsProof.Test262.TemplateCache.Start.enter
#print axioms JsProof.Test262.TemplateCache.Start.coherent
#print axioms JsProof.Test262.TemplateCache.Program.reenter
#print axioms JsProof.Test262.TemplateCache.Program.advance
#print axioms JsProof.Test262.TemplateCache.Later.usesFormals
#print axioms JsProof.Test262.TemplateCache.environment
#print axioms JsProof.Test262.TemplateCache.Capture
#print axioms JsProof.Test262.TemplateCache.capture
#print axioms JsProof.Test262.TemplateCache.Captured
#print axioms JsProof.Test262.TemplateCache.capture_iff
#print axioms JsProof.Test262.TemplateCache.Captured.called
#print axioms JsProof.Test262.TemplateCache.Compilation.Context
#print axioms JsProof.Test262.TemplateCache.Compilation.Context.finish
#print axioms JsProof.Test262.TemplateCache.Compilation.engine
#print axioms JsProof.Test262.TemplateCache.Compilation.direct
#print axioms JsProof.Test262.TemplateCache.Compilation.disabled
#print axioms JsProof.Test262.TemplateCache.Compilation.anonymous
#print axioms JsProof.Test262.TemplateCache.Compilation.Recompiled
#print axioms JsProof.Test262.TemplateCache.Compilation.recompiles
#print axioms JsProof.Test262.TemplateCache.nullValue
#print axioms JsProof.Test262.TemplateCache.nonNull
#print axioms JsProof.Test262.TemplateCache.assertWhen
#print axioms JsProof.Test262.TemplateCache.save
#print axioms JsProof.Test262.TemplateCache.saved
#print axioms JsProof.Test262.TemplateCache.compare
#print axioms JsProof.Test262.TemplateCache.compared
#print axioms JsProof.Test262.TemplateCache.Trial
#print axioms JsProof.Test262.TemplateCache.execute
#print axioms JsProof.Test262.TemplateCache.Reached
#print axioms JsProof.Test262.TemplateCache.reentry
#print axioms JsProof.Test262.TemplateCache.execute_iff
#print axioms JsProof.Test262.TemplateCache.Trial.context
#print axioms JsProof.Test262.TemplateCache.Observed
#print axioms JsProof.Test262.TemplateCache.Reached.observed
#print axioms JsProof.Test262.TemplateCache.closures_differ
#print axioms JsProof.Test262.TemplateCache.check
#print axioms JsProof.Test262.TemplateCache.Effects
#print axioms JsProof.Test262.TemplateCache.check_iff
#print axioms JsProof.Test262.TemplateCache.declared_result
#print axioms JsProof.Test262.TemplateCache.Read.definition
#print axioms JsProof.Test262.TemplateCache.Read.initNull
#print axioms JsProof.Test262.TemplateCache.Read.clear
#print axioms JsProof.Test262.TemplateCache.Read.saveFirst
#print axioms JsProof.Test262.TemplateCache.Read.test
#print axioms JsProof.Test262.TemplateCache.Read.prelude
#print axioms JsProof.Test262.TemplateCache.Read.factoryCall
#print axioms JsProof.Test262.TemplateCache.Read.namedCall
#print axioms JsProof.Test262.TemplateCache.Read.first
#print axioms JsProof.Test262.TemplateCache.Read.later
#print axioms JsProof.Test262.TemplateCache.Read.comparison
#print axioms JsProof.Test262.TemplateCache.Read.ordinary
#print axioms JsProof.Test262.TemplateCache.Read.twoTags
#print axioms JsProof.Test262.TemplateCache.Read.script
#print axioms JsProof.Test262.TemplateCache.parse
#print axioms JsProof.Test262.TemplateCache.parse_iff
#print axioms JsProof.Test262.TemplateCache.Pass
#print axioms JsProof.Test262.TemplateCache.pass_both
#print axioms JsProof.Test262.TemplateCache.replay
#print axioms JsProof.Test262.TemplateCache.Pass.source
#print axioms JsProof.Test262.TemplateCache.Pass.static_only
#print axioms JsProof.Test262.TemplateCache.Tests.closures
#print axioms JsProof.Test262.TemplateCache.Tests.recompiled
#print axioms JsProof.Test262.TemplateCache.Tests.formals
#print axioms JsProof.Test262.TemplateCache.Tests.same_text
#print axioms JsProof.Test262.TemplateCache.Tests.two_cooked_equal
#print axioms JsProof.Test262.TemplateCache.Tests.no_dynamic
#print axioms JsProof.Test262.TemplateCache.Tests.no_upgrade
#print axioms JsProof.Test262.TemplateCache.Tests.no_source_reuse
#print axioms JsProof.Test262.TemplateCache.Tests.no_closure_key
#print axioms JsProof.Test262.TemplateCache.Tests.no_shadowing
#print axioms JsProof.Test262.TemplateCache.Tests.no_extra_eval
#print axioms JsProof.Test262.TemplateCache.Tests.no_extra_closure
#print axioms JsProof.Test262.TemplateCache.Tests.no_fragmented_operator
