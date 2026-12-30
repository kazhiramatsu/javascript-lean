import Test262FormalPatterns
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.FormalPatterns.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

def earlier : Params := ⟨[⟨.array [],none⟩,⟨.object [],none⟩],none⟩
def later : Params := ⟨[],some (.object ["z"])⟩
example : earlier.count = 2 ∧ later.count = 0 := ⟨rfl,rfl⟩
example : winners [("first",later),("second",earlier),("first",earlier)] =
    [("second",earlier),("first",earlier)] := by kernel_rfl
example : completed true [("first",later)] = .normal (GeneratorMeta.str "use strict") := rfl
example : completed false [("first",later)] = .normal .undef := rfl
example : (Destructuring.Read.distinct ((Params.mk [⟨.array ["a","b"],none⟩]
    (some (.object ["c","a"]))).names)) = false := by kernel_rfl

example : inspect "function pair(x,...{p:q,r:[y=12]}){} function fold([x,...[z]]){} function pair([{v:w}],b,...{r}){}" = some true := by kernel_rfl
example : inspect "assert.sameValue(((x, {f=2}, ...[z])=>{}).length,2);assert.sameValue((async function*([value=1],b,b2=3,c){}).length,2);" = some true := by kernel_rfl
example : inspect "assert.sameValue((function(...{p,q}){}).length,0);" = some true := by kernel_rfl
example : inspect "assert.sameValue((function({p=8},[v=1]){}).length,2);" = some true := by kernel_rfl
example : inspect "assert.sameValue((function({p=8},[v=1]){}).length,0);" = some false := by kernel_rfl
example : inspect "assert.sameValue((function(a,b=7,c){}).length,2);" = some false := by kernel_rfl
example : inspect "assert.sameValue((function*([a,b]){}).length,2);" = some false := by kernel_rfl
example : inspect "assert.sameValue((async(...[x])=>{}).length,1);" = some false := by kernel_rfl
example : inspect "assert.sameValue((async(...[x])=>{}).length,0);" = some true := by kernel_rfl
example : inspect "assert.sameValue((async\n(...[x])=>{}).length,0);" = none := by kernel_rfl
example : inspect "assert.sameValue((async/*\n*/function*([v]){}).length,1);" = none := by kernel_rfl
example : inspect "assert.sameValue((({x})\n=>{}).length,1);" = none := by kernel_rfl
example : inspect "function probe([,,,,,...{p:q}]){}" = some true := by kernel_rfl
example : inspect "function probe({x:{y:[u,,...v]}},a=9,...[z]){}" = some true := by kernel_rfl
example : inspect "function probe(x,x){}" = none := by kernel_rfl
example : inspect "function probe(x,...[x]){}" = none := by kernel_rfl
example : inspect "function probe([,a,{p:a}]){}" = none := by kernel_rfl
example : inspect "function probe({x:[v],y:{...v}}){}" = none := by kernel_rfl
example : inspect "function probe(...{x}=1){}" = none := by kernel_rfl
example : inspect "function probe(...[],x){}" = none := by kernel_rfl
example : inspect "function probe(...{}, ){}" = none := by kernel_rfl
example : inspect "function probe([...x,]){}" = none := by kernel_rfl
example : inspect "function probe({...[]}){}" = none := by kernel_rfl
example : inspect "function probe(...{p:q,r...s}){}" = none := by kernel_rfl
example : inspect "function probe({,}){}" = none := by kernel_rfl
example : inspect "function probe(...[,x,,y=]){}" = none := by kernel_rfl
example : inspect "function probe({x:arguments}){}" = none := by kernel_rfl
example : inspect "function probe([yield]){}" = none := by kernel_rfl
example : inspect "function eval([a]){}" = none := by kernel_rfl
example : inspect "function n([a,a]){}function n([p]){}" = none := by kernel_rfl
example : inspect "function probe(x){}n();" = none := by kernel_rfl
example : inspect "" = none := by kernel_rfl

example : inspect "assert.sameValue(async function(a,...rest){}.length,1);assert.sameValue(async function(a,b=0,c){}.length,1);" = some true := by kernel_rfl
example : inspect "assert.sameValue(async function(a,...rest){}.length,2);" = some false := by kernel_rfl
example : inspect "assert.sameValue(async function(a,...rest,){}.length,1);" = none := by kernel_rfl
example : inspect "assert.sameValue(async function(a,await){}.length,2);" = none := by kernel_rfl
example : inspect "assert.sameValue(async function(a,a){}.length,2);" = none := by kernel_rfl
example : inspect "assert.sameValue(async\nfunction(a){}.length,1);" = none := by kernel_rfl
example : inspect "assert.sameValue(async(a)=>{}.length,1);" = none := by kernel_rfl
example : inspect "assert.sameValue(async function*(a){}.length,1);" = none := by kernel_rfl

end JsProof.Test262.FormalPatterns.Tests

#print axioms JsProof.Test262.FormalPatterns.lengthSubject

#print axioms JsProof.Test262.FormalPatterns.Head
#print axioms JsProof.Test262.FormalPatterns.Head.bound
#print axioms JsProof.Test262.FormalPatterns.Head.toRest
#print axioms JsProof.Test262.FormalPatterns.Single
#print axioms JsProof.Test262.FormalPatterns.Single.project
#print axioms JsProof.Test262.FormalPatterns.Params
#print axioms JsProof.Test262.FormalPatterns.Params.names
#print axioms JsProof.Test262.FormalPatterns.Params.valid
#print axioms JsProof.Test262.FormalPatterns.Params.project
#print axioms JsProof.Test262.FormalPatterns.Params.count
#print axioms JsProof.Test262.FormalPatterns.Params.signature
#print axioms JsProof.Test262.FormalPatterns.counted
#print axioms JsProof.Test262.FormalPatterns.top_default
#print axioms JsProof.Test262.FormalPatterns.ordinary
#print axioms JsProof.Test262.FormalPatterns.same_rest
#print axioms JsProof.Test262.FormalPatterns.one
#print axioms JsProof.Test262.FormalPatterns.descriptor
#print axioms JsProof.Test262.FormalPatterns.Query
#print axioms JsProof.Test262.FormalPatterns.Query.check
#print axioms JsProof.Test262.FormalPatterns.Query.closure
#print axioms JsProof.Test262.FormalPatterns.Query.Read
#print axioms JsProof.Test262.FormalPatterns.Query.Ran
#print axioms JsProof.Test262.FormalPatterns.query
#print axioms JsProof.Test262.FormalPatterns.Declaration
#print axioms JsProof.Test262.FormalPatterns.winners
#print axioms JsProof.Test262.FormalPatterns.chosen
#print axioms JsProof.Test262.FormalPatterns.rightmost
#print axioms JsProof.Test262.FormalPatterns.same_name
#print axioms JsProof.Test262.FormalPatterns.shadow
#print axioms JsProof.Test262.FormalPatterns.root
#print axioms JsProof.Test262.FormalPatterns.start
#print axioms JsProof.Test262.FormalPatterns.install
#print axioms JsProof.Test262.FormalPatterns.bound
#print axioms JsProof.Test262.FormalPatterns.separated
#print axioms JsProof.Test262.FormalPatterns.bind_here
#print axioms JsProof.Test262.FormalPatterns.bind_other
#print axioms JsProof.Test262.FormalPatterns.placed
#print axioms JsProof.Test262.FormalPatterns.subsequent
#print axioms JsProof.Test262.FormalPatterns.Step
#print axioms JsProof.Test262.FormalPatterns.Remain
#print axioms JsProof.Test262.FormalPatterns.Saved
#print axioms JsProof.Test262.FormalPatterns.save
#print axioms JsProof.Test262.FormalPatterns.excludes
#print axioms JsProof.Test262.FormalPatterns.compatible
#print axioms JsProof.Test262.FormalPatterns.reserve
#print axioms JsProof.Test262.FormalPatterns.excluded
#print axioms JsProof.Test262.FormalPatterns.reserved
#print axioms JsProof.Test262.FormalPatterns.Instantiated
#print axioms JsProof.Test262.FormalPatterns.keep
#print axioms JsProof.Test262.FormalPatterns.saved
#print axioms JsProof.Test262.FormalPatterns.built
#print axioms JsProof.Test262.FormalPatterns.Visible
#print axioms JsProof.Test262.FormalPatterns.visible
#print axioms JsProof.Test262.FormalPatterns.empty
#print axioms JsProof.Test262.FormalPatterns.Initialized
#print axioms JsProof.Test262.FormalPatterns.initialized
#print axioms JsProof.Test262.FormalPatterns.lex
#print axioms JsProof.Test262.FormalPatterns.scanned
#print axioms JsProof.Test262.FormalPatterns.value
#print axioms JsProof.Test262.FormalPatterns.grammar
#print axioms JsProof.Test262.FormalPatterns.binding
#print axioms JsProof.Test262.FormalPatterns.head
#print axioms JsProof.Test262.FormalPatterns.defaultValue
#print axioms JsProof.Test262.FormalPatterns.params
#print axioms JsProof.Test262.FormalPatterns.formals
#print axioms JsProof.Test262.FormalPatterns.declaration
#print axioms JsProof.Test262.FormalPatterns.expression
#print axioms JsProof.Test262.FormalPatterns.test
#print axioms JsProof.Test262.FormalPatterns.many
#print axioms JsProof.Test262.FormalPatterns.Program
#print axioms JsProof.Test262.FormalPatterns.parse
#print axioms JsProof.Test262.FormalPatterns.good
#print axioms JsProof.Test262.FormalPatterns.approved
#print axioms JsProof.Test262.FormalPatterns.emptyResult
#print axioms JsProof.Test262.FormalPatterns.empty_decls
#print axioms JsProof.Test262.FormalPatterns.completed
#print axioms JsProof.Test262.FormalPatterns.ending
#print axioms JsProof.Test262.FormalPatterns.Observed
#print axioms JsProof.Test262.FormalPatterns.each
#print axioms JsProof.Test262.FormalPatterns.evaluated
#print axioms JsProof.Test262.FormalPatterns.Pass
#print axioms JsProof.Test262.FormalPatterns.verified
#print axioms JsProof.Test262.FormalPatterns.Pass.replay
