import Test262TemplateFlow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.TemplateFlow.Tests


open GeneratorMeta (ascii)
def accepts (s : String) : Bool :=
  match lex s with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false



def chain (tail : String) :=
  "var callCount=0;var expected=['','a'];var tag=function(templateObject){" ++
  "assert.sameValue(templateObject[0],expected[callCount]);callCount++;return tag;}\n" ++
  "var result=tag```" ++ tail ++ "`;assert.sameValue(callCount,2);assert.sameValue(result,tag);"

def constructorCase (arg : String) :=
  "function Constructor(x){arg=x;}var tag=function(x){templateObject=x;return Constructor;};" ++
  "var arg=null;var instance,templateObject;instance=new tag`a`;assert(instance instanceof Constructor);" ++
  "assert.sameValue(templateObject[0],'a');assert.sameValue(arg,undefined);" ++
  "instance=new tag`a`('b');assert.sameValue(templateObject[0],'a');assert.sameValue(arg,'" ++arg++"');"

def cache (op : String) :=
  "var expect;var cache=[];var site=0;function sameSite(){tag`x${site++}`;}" ++
  "function tag(parameter){if(!expect){expect=parameter;}cache.push(parameter);}" ++
  "sameSite();sameSite();tag`x${0}`;sameSite();sameSite();" ++
  "assert(cache[0]===expect);assert(cache[1]===expect);assert(cache[2]" ++op++ "expect);" ++
  "assert(cache[3]===expect);assert(cache[4]===expect);"

theorem order : accepts (chain "a") = true := by kernel_rfl
theorem fresh : accepts (constructorCase "b") = true := by kernel_rfl
theorem reused : accepts (cache "!==") = true := by kernel_rfl

theorem changed : accepts (chain "b") = false := by kernel_rfl
theorem badArg : accepts (constructorCase "c") = false := by kernel_rfl
theorem badSite : accepts (cache "===") = false := by kernel_rfl
theorem tail : accepts (chain "a" ++ "new tag;") = false := by kernel_rfl


end JsProof.Test262.TemplateFlow.Tests

#print axioms JsProof.Test262.TemplateFlow.Frame
#print axioms JsProof.Test262.TemplateFlow.Source
#print axioms JsProof.Test262.TemplateFlow.Body
#print axioms JsProof.Test262.TemplateFlow.Rule
#print axioms JsProof.Test262.TemplateFlow.Interpreter
#print axioms JsProof.Test262.TemplateFlow.run
#print axioms JsProof.Test262.TemplateFlow.Issued
#print axioms JsProof.Test262.TemplateFlow.Trace
#print axioms JsProof.Test262.TemplateFlow.Issued.advance
#print axioms JsProof.Test262.TemplateFlow.Trace.advance
#print axioms JsProof.Test262.TemplateFlow.Trace.size
#print axioms JsProof.Test262.TemplateFlow.run_iff
#print axioms JsProof.Test262.TemplateFlow.Trace.sameResult
#print axioms JsProof.Test262.TemplateFlow.compare
#print axioms JsProof.Test262.TemplateFlow.increment
#print axioms JsProof.Test262.TemplateFlow.Increment
#print axioms JsProof.Test262.TemplateFlow.increment_iff
#print axioms JsProof.Test262.TemplateFlow.Increment.stored
#print axioms JsProof.Test262.TemplateFlow.Chain.Program
#print axioms JsProof.Test262.TemplateFlow.Chain.entry
#print axioms JsProof.Test262.TemplateFlow.Chain.ready
#print axioms JsProof.Test262.TemplateFlow.Chain.read
#print axioms JsProof.Test262.TemplateFlow.Chain.body
#print axioms JsProof.Test262.TemplateFlow.Chain.Returned
#print axioms JsProof.Test262.TemplateFlow.Chain.returned_iff
#print axioms JsProof.Test262.TemplateFlow.Chain.machine
#print axioms JsProof.Test262.TemplateFlow.Chain.invoked
#print axioms JsProof.Test262.TemplateFlow.Chain.indexed
#print axioms JsProof.Test262.TemplateFlow.Chain.size
#print axioms JsProof.Test262.TemplateFlow.Chain.execute
#print axioms JsProof.Test262.TemplateFlow.Chain.Seen
#print axioms JsProof.Test262.TemplateFlow.Chain.Effects
#print axioms JsProof.Test262.TemplateFlow.Chain.execute_iff
#print axioms JsProof.Test262.TemplateFlow.Chain.Seen.effects
#print axioms JsProof.Test262.TemplateFlow.Cache.caller
#print axioms JsProof.Test262.TemplateFlow.Cache.tag
#print axioms JsProof.Test262.TemplateFlow.Cache.list
#print axioms JsProof.Test262.TemplateFlow.Cache.start
#print axioms JsProof.Test262.TemplateFlow.Cache.init
#print axioms JsProof.Test262.TemplateFlow.Cache.init_state
#print axioms JsProof.Test262.TemplateFlow.Cache.Operand
#print axioms JsProof.Test262.TemplateFlow.Cache.Operand.after
#print axioms JsProof.Test262.TemplateFlow.Cache.Operand.value
#print axioms JsProof.Test262.TemplateFlow.Cache.substitution
#print axioms JsProof.Test262.TemplateFlow.Cache.Substituted
#print axioms JsProof.Test262.TemplateFlow.Cache.substitution_iff
#print axioms JsProof.Test262.TemplateFlow.Cache.remember
#print axioms JsProof.Test262.TemplateFlow.Cache.Remembered
#print axioms JsProof.Test262.TemplateFlow.Cache.remember_iff
#print axioms JsProof.Test262.TemplateFlow.Cache.visit
#print axioms JsProof.Test262.TemplateFlow.Cache.Visited
#print axioms JsProof.Test262.TemplateFlow.Cache.visit_iff
#print axioms JsProof.Test262.TemplateFlow.Cache.Visited.advances
#print axioms JsProof.Test262.TemplateFlow.Cache.machine
#print axioms JsProof.Test262.TemplateFlow.Cache.Probe
#print axioms JsProof.Test262.TemplateFlow.Cache.Program
#print axioms JsProof.Test262.TemplateFlow.Cache.named
#print axioms JsProof.Test262.TemplateFlow.Cache.direct
#print axioms JsProof.Test262.TemplateFlow.Cache.stream
#print axioms JsProof.Test262.TemplateFlow.Cache.observe
#print axioms JsProof.Test262.TemplateFlow.Cache.Passed
#print axioms JsProof.Test262.TemplateFlow.Cache.observe_iff
#print axioms JsProof.Test262.TemplateFlow.Cache.tests
#print axioms JsProof.Test262.TemplateFlow.Cache.tests_iff
#print axioms JsProof.Test262.TemplateFlow.Cache.execute
#print axioms JsProof.Test262.TemplateFlow.Cache.Effects
#print axioms JsProof.Test262.TemplateFlow.Cache.execute_iff
#print axioms JsProof.Test262.TemplateFlow.Cache.posts
#print axioms JsProof.Test262.TemplateFlow.Cache.advanced
#print axioms JsProof.Test262.TemplateFlow.Cache.completed
#print axioms JsProof.Test262.TemplateFlow.New.ctor
#print axioms JsProof.Test262.TemplateFlow.New.tag
#print axioms JsProof.Test262.TemplateFlow.New.initial
#print axioms JsProof.Test262.TemplateFlow.New.declared
#print axioms JsProof.Test262.TemplateFlow.New.setup
#print axioms JsProof.Test262.TemplateFlow.New.installed
#print axioms JsProof.Test262.TemplateFlow.New.want
#print axioms JsProof.Test262.TemplateFlow.New.deny
#print axioms JsProof.Test262.TemplateFlow.New.combine
#print axioms JsProof.Test262.TemplateFlow.New.lookup
#print axioms JsProof.Test262.TemplateFlow.New.resolved
#print axioms JsProof.Test262.TemplateFlow.New.body
#print axioms JsProof.Test262.TemplateFlow.New.allocate
#print axioms JsProof.Test262.TemplateFlow.New.Allocation
#print axioms JsProof.Test262.TemplateFlow.New.make
#print axioms JsProof.Test262.TemplateFlow.New.Created
#print axioms JsProof.Test262.TemplateFlow.New.make_iff
#print axioms JsProof.Test262.TemplateFlow.New.Created.constructed
#print axioms JsProof.Test262.TemplateFlow.New.Created.advance
#print axioms JsProof.Test262.TemplateFlow.New.Probe
#print axioms JsProof.Test262.TemplateFlow.New.Program
#print axioms JsProof.Test262.TemplateFlow.New.ordinary
#print axioms JsProof.Test262.TemplateFlow.New.inherits
#print axioms JsProof.Test262.TemplateFlow.New.verify
#print axioms JsProof.Test262.TemplateFlow.New.Output
#print axioms JsProof.Test262.TemplateFlow.New.Output.after
#print axioms JsProof.Test262.TemplateFlow.New.site
#print axioms JsProof.Test262.TemplateFlow.New.call
#print axioms JsProof.Test262.TemplateFlow.New.Called
#print axioms JsProof.Test262.TemplateFlow.New.call_iff
#print axioms JsProof.Test262.TemplateFlow.New.Called.advance
#print axioms JsProof.Test262.TemplateFlow.New.execute
#print axioms JsProof.Test262.TemplateFlow.New.Effects
#print axioms JsProof.Test262.TemplateFlow.New.execute_iff
#print axioms JsProof.Test262.TemplateFlow.New.distinct
#print axioms JsProof.Test262.TemplateFlow.Program
#print axioms JsProof.Test262.TemplateFlow.lex
#print axioms JsProof.Test262.TemplateFlow.Read.texts
#print axioms JsProof.Test262.TemplateFlow.Read.calls
#print axioms JsProof.Test262.TemplateFlow.Read.chain
#print axioms JsProof.Test262.TemplateFlow.Read.observed
#print axioms JsProof.Test262.TemplateFlow.Read.construction
#print axioms JsProof.Test262.TemplateFlow.Read.construct
#print axioms JsProof.Test262.TemplateFlow.Read.site
#print axioms JsProof.Test262.TemplateFlow.Read.probe
#print axioms JsProof.Test262.TemplateFlow.Read.twice
#print axioms JsProof.Test262.TemplateFlow.Read.cache
#print axioms JsProof.Test262.TemplateFlow.Read.script
#print axioms JsProof.Test262.TemplateFlow.check
#print axioms JsProof.Test262.TemplateFlow.Effects
#print axioms JsProof.Test262.TemplateFlow.check_iff
#print axioms JsProof.Test262.TemplateFlow.parse
#print axioms JsProof.Test262.TemplateFlow.parse_iff
#print axioms JsProof.Test262.TemplateFlow.Pass
#print axioms JsProof.Test262.TemplateFlow.pass_both
#print axioms JsProof.Test262.TemplateFlow.replay
#print axioms JsProof.Test262.TemplateFlow.Tests.order
#print axioms JsProof.Test262.TemplateFlow.Tests.fresh
#print axioms JsProof.Test262.TemplateFlow.Tests.reused
#print axioms JsProof.Test262.TemplateFlow.Tests.changed
#print axioms JsProof.Test262.TemplateFlow.Tests.badArg
#print axioms JsProof.Test262.TemplateFlow.Tests.badSite
#print axioms JsProof.Test262.TemplateFlow.Tests.tail
