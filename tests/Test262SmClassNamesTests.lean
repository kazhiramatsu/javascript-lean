import Test262SmClassNames
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmClassNames.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

open GeneratorMeta (ascii num str)
def excluded (s : String) := Dynamic.rejected (ascii s)

example : excluded "({[v]})" = true := by kernel_rfl
example : excluded "({[v]:1})" = false := by kernel_rfl
example : excluded "({[4, 5]: 6})" = true := by kernel_rfl
example : excluded "({[(4, 5)]: 6})" = false := by kernel_rfl
example : excluded "({get [u]()})" = true := by kernel_rfl
example : excluded "({get [u](){}})" = false := by kernel_rfl
example : excluded "({set [u](a):1})" = true := by kernel_rfl
example : excluded "({set [u](a){}})" = false := by kernel_rfl
example : excluded "function f(){set[y](a):7}" = true := by kernel_rfl
example : excluded "function f(){[y]:8}" = true := by kernel_rfl
example : excluded "[[k]:8]" = true := by kernel_rfl
example : excluded "[[k]:4,8]" = true := by kernel_rfl
example : excluded "[[k],8]" = false := by kernel_rfl
example : excluded "[[k][8]]" = false := by kernel_rfl
example : excluded "[[k],[d,8]]" = false := by kernel_rfl
example : excluded "({[k]:8})" = false := by kernel_rfl
example : excluded "[set [x]:3]" = true := by kernel_rfl
example : excluded "a = {set@ [q](p){}}" = true := by kernel_rfl
example : excluded "a = {x:\"@\"}" = false := by kernel_rfl
example : excluded "a.9" = true := by kernel_rfl
example : excluded "a.x" = false := by kernel_rfl
example : excluded "a = {get /}" = false := by kernel_rfl
example : rejectsJSON (ascii "{[this]") = true := by kernel_rfl
example : rejectsJSON (ascii "{\"z\":4}") = false := by kernel_rfl
example : rejectsJSON (ascii "[]") = false := by kernel_rfl
example : (lex "a=6").toOption.isSome = true := by kernel_rfl

def lift (label : String) := (lex label).toOption.bind (fun t => row false t)
example : (lift "var i=0;a={[++i]:i} for(var i=1;i<2;i++)assert.sameValue(a[i],i);").isSome =
  false := by kernel_rfl
example : ((lex "var i=0").toOption.bind dynamic).isSome = false := by kernel_rfl

def demo : SmMethodYield.Row :=
  ⟨⟨6,8⟩,⟨7,10⟩,⟨false,6,ascii "alpha"⟩,⟨false,7,ascii "beta"⟩,
   true,⟨"alpha",8⟩,⟨"beta",10⟩,true⟩

example : Pause.executed demo = true := by kernel_rfl
example : Pause.executed {demo with completed := false} = false := by kernel_rfl
example : Pause.executed {demo with right := ⟨false,7,ascii "alpha"⟩} = false := by kernel_rfl

example : (Display.escape ArrowTemplate.plain Display.atom) = ascii "[x]" := by kernel_rfl
example : HarnessSelf.equal (str "FAIL") (num 3) = false := by kernel_rfl

example : inspect "var z = 7;" = none := by kernel_rfl

end JsProof.Test262.SmClassNames.Tests

#print axioms JsProof.Test262.SmClassNames.Dynamic.allowed
#print axioms JsProof.Test262.SmClassNames.Dynamic.scan
#print axioms JsProof.Test262.SmClassNames.Dynamic.Scanned
#print axioms JsProof.Test262.SmClassNames.Dynamic.scanned
#print axioms JsProof.Test262.SmClassNames.Dynamic.Need
#print axioms JsProof.Test262.SmClassNames.Dynamic.push
#print axioms JsProof.Test262.SmClassNames.Dynamic.nest
#print axioms JsProof.Test262.SmClassNames.Dynamic.Matched
#print axioms JsProof.Test262.SmClassNames.Dynamic.nest_iff
#print axioms JsProof.Test262.SmClassNames.Dynamic.Phase
#print axioms JsProof.Test262.SmClassNames.Dynamic.Phase.consume
#print axioms JsProof.Test262.SmClassNames.Dynamic.advance
#print axioms JsProof.Test262.SmClassNames.Dynamic.walk
#print axioms JsProof.Test262.SmClassNames.Dynamic.Consistent
#print axioms JsProof.Test262.SmClassNames.Dynamic.Offending
#print axioms JsProof.Test262.SmClassNames.Dynamic.walk_iff
#print axioms JsProof.Test262.SmClassNames.Dynamic.fault_iff
#print axioms JsProof.Test262.SmClassNames.Dynamic.candidate
#print axioms JsProof.Test262.SmClassNames.Dynamic.Possible
#print axioms JsProof.Test262.SmClassNames.Dynamic.candidate_iff
#print axioms JsProof.Test262.SmClassNames.Dynamic.exclusion
#print axioms JsProof.Test262.SmClassNames.Dynamic.Fault
#print axioms JsProof.Test262.SmClassNames.Dynamic.rejected
#print axioms JsProof.Test262.SmClassNames.Dynamic.rejected_iff
#print axioms JsProof.Test262.SmClassNames.Dynamic.Fault.witness
#print axioms JsProof.Test262.SmClassNames.Dynamic.Errors
#print axioms JsProof.Test262.SmClassNames.Dynamic.errors_iff
#print axioms JsProof.Test262.SmClassNames.Dynamic.Errors.effects
#print axioms JsProof.Test262.SmClassNames.Scope.global
#print axioms JsProof.Test262.SmClassNames.Scope.env
#print axioms JsProof.Test262.SmClassNames.Scope.chain
#print axioms JsProof.Test262.SmClassNames.Scope.cell
#print axioms JsProof.Test262.SmClassNames.Scope.empty
#print axioms JsProof.Test262.SmClassNames.Scope.published
#print axioms JsProof.Test262.SmClassNames.Scope.absent
#print axioms JsProof.Test262.SmClassNames.Scope.readFault
#print axioms JsProof.Test262.SmClassNames.Scope.write
#print axioms JsProof.Test262.SmClassNames.Scope.Second
#print axioms JsProof.Test262.SmClassNames.Scope.checked
#print axioms JsProof.Test262.SmClassNames.Protected.before
#print axioms JsProof.Test262.SmClassNames.Protected.fields
#print axioms JsProof.Test262.SmClassNames.Protected.parent
#print axioms JsProof.Test262.SmClassNames.Protected.installed
#print axioms JsProof.Test262.SmClassNames.Protected.empty
#print axioms JsProof.Test262.SmClassNames.Protected.target
#print axioms JsProof.Test262.SmClassNames.Protected.trap
#print axioms JsProof.Test262.SmClassNames.Protected.Poisoned
#print axioms JsProof.Test262.SmClassNames.Protected.poisoned
#print axioms JsProof.Test262.SmClassNames.Protected.object
#print axioms JsProof.Test262.SmClassNames.Protected.box
#print axioms JsProof.Test262.SmClassNames.Protected.own
#print axioms JsProof.Test262.SmClassNames.Protected.redefined
#print axioms JsProof.Test262.SmClassNames.Protected.twice
#print axioms JsProof.Test262.SmClassNames.Eval.right
#print axioms JsProof.Test262.SmClassNames.Eval.tail
#print axioms JsProof.Test262.SmClassNames.Eval.append
#print axioms JsProof.Test262.SmClassNames.Eval.code
#print axioms JsProof.Test262.SmClassNames.Eval.Emit
#print axioms JsProof.Test262.SmClassNames.Eval.Fragments
#print axioms JsProof.Test262.SmClassNames.Eval.literal
#print axioms JsProof.Test262.SmClassNames.Eval.Literal
#print axioms JsProof.Test262.SmClassNames.Eval.formed
#print axioms JsProof.Test262.SmClassNames.Eval.base
#print axioms JsProof.Test262.SmClassNames.Eval.cell
#print axioms JsProof.Test262.SmClassNames.Eval.table
#print axioms JsProof.Test262.SmClassNames.Eval.indexed
#print axioms JsProof.Test262.SmClassNames.Eval.free
#print axioms JsProof.Test262.SmClassNames.Eval.finishTable
#print axioms JsProof.Test262.SmClassNames.Eval.applied
#print axioms JsProof.Test262.SmClassNames.Eval.last
#print axioms JsProof.Test262.SmClassNames.Eval.final
#print axioms JsProof.Test262.SmClassNames.Eval.check
#print axioms JsProof.Test262.SmClassNames.Eval.reads
#print axioms JsProof.Test262.SmClassNames.Eval.Check
#print axioms JsProof.Test262.SmClassNames.Eval.Finished
#print axioms JsProof.Test262.SmClassNames.Eval.finished
#print axioms JsProof.Test262.SmClassNames.Storage.initial
#print axioms JsProof.Test262.SmClassNames.Storage.array
#print axioms JsProof.Test262.SmClassNames.Storage.obj
#print axioms JsProof.Test262.SmClassNames.Storage.heap
#print axioms JsProof.Test262.SmClassNames.Storage.Each
#print axioms JsProof.Test262.SmClassNames.Storage.loop
#print axioms JsProof.Test262.SmClassNames.Storage.Observed
#print axioms JsProof.Test262.SmClassNames.Storage.result
#print axioms JsProof.Test262.SmClassNames.Storage.row
#print axioms JsProof.Test262.SmClassNames.Storage.Entry
#print axioms JsProof.Test262.SmClassNames.Storage.entries
#print axioms JsProof.Test262.SmClassNames.Storage.page
#print axioms JsProof.Test262.SmClassNames.Storage.extra
#print axioms JsProof.Test262.SmClassNames.Storage.See
#print axioms JsProof.Test262.SmClassNames.Storage.readEight
#print axioms JsProof.Test262.SmClassNames.Storage.visible
#print axioms JsProof.Test262.SmClassNames.Storage.small
#print axioms JsProof.Test262.SmClassNames.Storage.sparse
#print axioms JsProof.Test262.SmClassNames.Access.Entry
#print axioms JsProof.Test262.SmClassNames.Access.Entry.kind
#print axioms JsProof.Test262.SmClassNames.Access.Entry.function
#print axioms JsProof.Test262.SmClassNames.Access.Registry
#print axioms JsProof.Test262.SmClassNames.Access.lookup
#print axioms JsProof.Test262.SmClassNames.Access.invoke
#print axioms JsProof.Test262.SmClassNames.Access.put
#print axioms JsProof.Test262.SmClassNames.Access.put_iff
#print axioms JsProof.Test262.SmClassNames.Access.build
#print axioms JsProof.Test262.SmClassNames.Access.Built
#print axioms JsProof.Test262.SmClassNames.Access.built_iff
#print axioms JsProof.Test262.SmClassNames.Access.getter
#print axioms JsProof.Test262.SmClassNames.Access.setter
#print axioms JsProof.Test262.SmClassNames.Access.session
#print axioms JsProof.Test262.SmClassNames.Access.Checked
#print axioms JsProof.Test262.SmClassNames.Access.keyA
#print axioms JsProof.Test262.SmClassNames.Access.single
#print axioms JsProof.Test262.SmClassNames.Access.cell
#print axioms JsProof.Test262.SmClassNames.Access.earlier
#print axioms JsProof.Test262.SmClassNames.Access.sym
#print axioms JsProof.Test262.SmClassNames.Access.keyB
#print axioms JsProof.Test262.SmClassNames.Access.repeated
#print axioms JsProof.Test262.SmClassNames.Access.initial
#print axioms JsProof.Test262.SmClassNames.Access.overwritten
#print axioms JsProof.Test262.SmClassNames.Display.atom
#print axioms JsProof.Test262.SmClassNames.Display.escape
#print axioms JsProof.Test262.SmClassNames.Display.spelling
#print axioms JsProof.Test262.SmClassNames.Display.retained
#print axioms JsProof.Test262.SmClassNames.Display.source
#print axioms JsProof.Test262.SmClassNames.Display.temporary
#print axioms JsProof.Test262.SmClassNames.Display.temp
#print axioms JsProof.Test262.SmClassNames.Display.computed
#print axioms JsProof.Test262.SmClassNames.Display.entries
#print axioms JsProof.Test262.SmClassNames.Display.Ended
#print axioms JsProof.Test262.SmClassNames.Display.exact
#print axioms JsProof.Test262.SmClassNames.Display.counter
#print axioms JsProof.Test262.SmClassNames.Display.same_behavior
#print axioms JsProof.Test262.SmClassNames.regex
#print axioms JsProof.Test262.SmClassNames.piece
#print axioms JsProof.Test262.SmClassNames.scheme
#print axioms JsProof.Test262.SmClassNames.lex
#print axioms JsProof.Test262.SmClassNames.assertion
#print axioms JsProof.Test262.SmClassNames.returnFrom
#print axioms JsProof.Test262.SmClassNames.unbound
#print axioms JsProof.Test262.SmClassNames.begin
#print axioms JsProof.Test262.SmClassNames.checkIndex
#print axioms JsProof.Test262.SmClassNames.twoFields
#print axioms JsProof.Test262.SmClassNames.increment
#print axioms JsProof.Test262.SmClassNames.consecutive
#print axioms JsProof.Test262.SmClassNames.descriptor
#print axioms JsProof.Test262.SmClassNames.Head
#print axioms JsProof.Test262.SmClassNames.decodeHead
#print axioms JsProof.Test262.SmClassNames.traps
#print axioms JsProof.Test262.SmClassNames.xKey
#print axioms JsProof.Test262.SmClassNames.sameNumber
#print axioms JsProof.Test262.SmClassNames.xCheck
#print axioms JsProof.Test262.SmClassNames.repeated
#print axioms JsProof.Test262.SmClassNames.symbols
#print axioms JsProof.Test262.SmClassNames.loop
#print axioms JsProof.Test262.SmClassNames.array
#print axioms JsProof.Test262.SmClassNames.elements
#print axioms JsProof.Test262.SmClassNames.row
#print axioms JsProof.Test262.SmClassNames.dynamic
#print axioms JsProof.Test262.SmClassNames.Middle
#print axioms JsProof.Test262.SmClassNames.decodeMiddle
#print axioms JsProof.Test262.SmClassNames.generator
#print axioms JsProof.Test262.SmClassNames.getter
#print axioms JsProof.Test262.SmClassNames.setter
#print axioms JsProof.Test262.SmClassNames.expectThrow
#print axioms JsProof.Test262.SmClassNames.pair
#print axioms JsProof.Test262.SmClassNames.actions
#print axioms JsProof.Test262.SmClassNames.finalAccess
#print axioms JsProof.Test262.SmClassNames.Program
#print axioms JsProof.Test262.SmClassNames.parse
#print axioms JsProof.Test262.SmClassNames.Sequence.Part
#print axioms JsProof.Test262.SmClassNames.Sequence.parts
#print axioms JsProof.Test262.SmClassNames.Sequence.next
#print axioms JsProof.Test262.SmClassNames.Sequence.act
#print axioms JsProof.Test262.SmClassNames.Sequence.Steps
#print axioms JsProof.Test262.SmClassNames.Sequence.afterA
#print axioms JsProof.Test262.SmClassNames.Sequence.afterB
#print axioms JsProof.Test262.SmClassNames.Sequence.afterC
#print axioms JsProof.Test262.SmClassNames.Sequence.afterD
#print axioms JsProof.Test262.SmClassNames.Sequence.own
#print axioms JsProof.Test262.SmClassNames.Sequence.ordered
#print axioms JsProof.Test262.SmClassNames.Pause.origin
#print axioms JsProof.Test262.SmClassNames.Pause.proto
#print axioms JsProof.Test262.SmClassNames.Pause.callable
#print axioms JsProof.Test262.SmClassNames.Pause.created
#print axioms JsProof.Test262.SmClassNames.Pause.opened
#print axioms JsProof.Test262.SmClassNames.Pause.Completed
#print axioms JsProof.Test262.SmClassNames.Pause.executed
#print axioms JsProof.Test262.SmClassNames.Pause.done_iff
#print axioms JsProof.Test262.SmClassNames.rejectsJSON
#print axioms JsProof.Test262.SmClassNames.json_iff
#print axioms JsProof.Test262.SmClassNames.start
#print axioms JsProof.Test262.SmClassNames.afterFirst
#print axioms JsProof.Test262.SmClassNames.afterSecond
#print axioms JsProof.Test262.SmClassNames.Failures
#print axioms JsProof.Test262.SmClassNames.failureChecks
#print axioms JsProof.Test262.SmClassNames.failure_iff
#print axioms JsProof.Test262.SmClassNames.Program.plain
#print axioms JsProof.Test262.SmClassNames.Program.expected
#print axioms JsProof.Test262.SmClassNames.Program.growth
#print axioms JsProof.Test262.SmClassNames.Failures.count
#print axioms JsProof.Test262.SmClassNames.approved
#print axioms JsProof.Test262.SmClassNames.LiteralEffects
#print axioms JsProof.Test262.SmClassNames.observed
#print axioms JsProof.Test262.SmClassNames.Runs
#print axioms JsProof.Test262.SmClassNames.approved_iff
#print axioms JsProof.Test262.SmClassNames.Pass
#print axioms JsProof.Test262.SmClassNames.verified
#print axioms JsProof.Test262.SmClassNames.Pass.replay
