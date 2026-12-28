import Test262ForInHead
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ForInHead.Tests

def accepted (mode : Mode) (src : String) : Bool :=
  match AsyncFromSync.lexAll src with
  | .ok ts => match read mode ts with
    | some tasks => check tasks
    | none => false
  | .error _ => false

def repeated (value : String) :=
  "var iterCount=0;for(var [x,x] in {ab:37}){" ++
  "assert.sameValue(x,'" ++ value ++ "');iterCount+=1;}assert.sameValue(iterCount,1);"

example : accepted .both (repeated "b") = true := by kernel_rfl
example : accepted .both (repeated "a") = false := by kernel_rfl

example : accepted .sloppy "for(var x in null) let /*\n*/ x = false;" = true := by kernel_rfl
example : accepted .sloppy "for(var x in null) let /**/ x = false;" = false := by kernel_rfl
example : accepted .sloppy (repeated "b") = false := by kernel_rfl
example : accepted .both (repeated "b" ++ ";") = false := by kernel_rfl
example : accepted .sloppy "for(var x in null) let //end\n {}" = true := by kernel_rfl
example : accepted .sloppy "for(var x in null) let {}" = false := by kernel_rfl
example : accepted .sloppy "for(var x in null) let\n {x=1;}" = false := by kernel_rfl
example : accepted .sloppy "for(let in {}){}" = true := by kernel_rfl
example : accepted .both "for(let in {}){}" = false := by kernel_rfl
example : accepted .sloppy "for(let in {key:42}){}" = false := by kernel_rfl
example : accepted .both "for(var x in null) let\n x = false;" = false := by kernel_rfl

def setter (idx : String) :=
  "var obj=Object.create(null);var let,value;obj.key=1;for(let in obj);" ++
  "assert.sameValue(let,'key','IdentifierReference');" ++
  "Object.defineProperty(Array.prototype,'1',{set:function(param){value=param;}});" ++
  "for([let][" ++ idx ++ "] in obj);assert.sameValue(value,'key','MemberExpression');"

example : accepted .sloppy (setter "1") = true := by kernel_rfl
example : accepted .sloppy (setter "0") = false := by kernel_rfl
example : accepted .both (setter "1") = false := by kernel_rfl
example : observe (.count .twice (.literal [55357,56832,113] .undef)) =
    some [.normal (ForInScope.text [113]),.normal (ForOf.Lexical.num 1)] := by kernel_rfl
example : observe (.count .twice (.literal [55357,56832] .undef)) =
    some [.normal .undef,.normal (ForOf.Lexical.num 1)] := by kernel_rfl
example : observe (.count .variable .null) = none := by kernel_rfl
example : observe (.count .bare .empty) = none := by kernel_rfl

end JsProof.Test262.ForInHead.Tests

#print axioms JsProof.Test262.ForInHead.one
#print axioms JsProof.Test262.ForInHead.slot
#print axioms JsProof.Test262.ForInHead.proto
#print axioms JsProof.Test262.ForInHead.install
#print axioms JsProof.Test262.ForInHead.installed
#print axioms JsProof.Test262.ForInHead.setup
#print axioms JsProof.Test262.ForInHead.recorded
#print axioms JsProof.Test262.ForInHead.Event
#print axioms JsProof.Test262.ForInHead.State
#print axioms JsProof.Test262.ForInHead.invoke
#print axioms JsProof.Test262.ForInHead.array
#print axioms JsProof.Test262.ForInHead.world
#print axioms JsProof.Test262.ForInHead.sent
#print axioms JsProof.Test262.ForInHead.inherited
#print axioms JsProof.Test262.ForInHead.accepted
#print axioms JsProof.Test262.ForInHead.put
#print axioms JsProof.Test262.ForInHead.put_exact
#print axioms JsProof.Test262.ForInHead.after_set
#print axioms JsProof.Test262.ForInHead.Subject
#print axioms JsProof.Test262.ForInHead.Enumeration
#print axioms JsProof.Test262.ForInHead.simple
#print axioms JsProof.Test262.ForInHead.fresh
#print axioms JsProof.Test262.ForInHead.prepared
#print axioms JsProof.Test262.ForInHead.acquire
#print axioms JsProof.Test262.ForInHead.literal
#print axioms JsProof.Test262.ForInHead.discard
#print axioms JsProof.Test262.ForInHead.created
#print axioms JsProof.Test262.ForInHead.no_keys
#print axioms JsProof.Test262.ForInHead.never_pulls
#print axioms JsProof.Test262.ForInHead.Target
#print axioms JsProof.Test262.ForInHead.outer
#print axioms JsProof.Test262.ForInHead.lexical
#print axioms JsProof.Test262.ForInHead.assign
#print axioms JsProof.Test262.ForInHead.actual
#print axioms JsProof.Test262.ForInHead.binding
#print axioms JsProof.Test262.ForInHead.counted
#print axioms JsProof.Test262.ForInHead.one_visit
#print axioms JsProof.Test262.ForInHead.last_write
#print axioms JsProof.Test262.ForInHead.grouped
#print axioms JsProof.Test262.ForInHead.pattern
#print axioms JsProof.Test262.ForInHead.first_only
#print axioms JsProof.Test262.ForInHead.firstPass
#print axioms JsProof.Test262.ForInHead.secondPass
#print axioms JsProof.Test262.ForInHead.dual
#print axioms JsProof.Test262.ForInHead.holder
#print axioms JsProof.Test262.ForInHead.both_walks
#print axioms JsProof.Test262.ForInHead.dual_exact
#print axioms JsProof.Test262.ForInHead.results
#print axioms JsProof.Test262.ForInHead.captured
#print axioms JsProof.Test262.ForInHead.Mode
#print axioms JsProof.Test262.ForInHead.Action
#print axioms JsProof.Test262.ForInHead.observe
#print axioms JsProof.Test262.ForInHead.Program
#print axioms JsProof.Test262.ForInHead.check
#print axioms JsProof.Test262.ForInHead.Observed
#print axioms JsProof.Test262.ForInHead.check_iff
#print axioms JsProof.Test262.ForInHead.setupNames
#print axioms JsProof.Test262.ForInHead.target
#print axioms JsProof.Test262.ForInHead.observed
#print axioms JsProof.Test262.ForInHead.source
#print axioms JsProof.Test262.ForInHead.afterHead
#print axioms JsProof.Test262.ForInHead.count
#print axioms JsProof.Test262.ForInHead.count_shape
#print axioms JsProof.Test262.ForInHead.createObject
#print axioms JsProof.Test262.ForInHead.property
#print axioms JsProof.Test262.ForInHead.destructure
#print axioms JsProof.Test262.ForInHead.inheritedRead
#print axioms JsProof.Test262.ForInHead.skipped
#print axioms JsProof.Test262.ForInHead.asi
#print axioms JsProof.Test262.ForInHead.read
#print axioms JsProof.Test262.ForInHead.allowed
#print axioms JsProof.Test262.ForInHead.Pass
#print axioms JsProof.Test262.ForInHead.pass_both
#print axioms JsProof.Test262.ForInHead.pass_sloppy
#print axioms JsProof.Test262.ForInHead.replay
#print axioms JsProof.Test262.ForInHead.no_strict_ident
