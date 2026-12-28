import Test262ChainFlow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ChainFlow.Tests

def accepts (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false


def counted (sep expected : String) :=
  "const a=undefined;let x=9;a?.[++x]" ++ sep ++ "a?.b.c(++x).d;" ++
  "undefined?.[++x]\nundefined?.b.c(++x).d;assert.sameValue(" ++ expected ++ ",x);"

def computed (n : String) :=
  "const a=undefined;const b={e:0};const c={};c[undefined]=5;const d=[7];" ++
  "assert.sameValue(undefined,a?.[a?.b]);assert.sameValue(" ++ n ++ ",c?.[a?.b]);" ++
  "assert.sameValue(7,d?.[b?.e]);"

example : accepts (counted "/*\n*/" "9") = true := by kernel_rfl
example : accepts (computed "5") = true := by kernel_rfl

example : accepts (counted " " "9") = false := by kernel_rfl
example : accepts (counted ";" "10") = false := by kernel_rfl
example : accepts (computed "7") = false := by kernel_rfl
example : accepts (computed "5" ++ "alert(1);") = false := by kernel_rfl

def nested (gap : String) :=
  "const obj={a:{b:31}};function fn(){return" ++ gap ++ "{};}" ++
  "assert.sameValue(31,obj?.a?.b);assert.sameValue(undefined,fn()?.a?.b);"

example : accepts (nested " ") = true := by kernel_rfl
example : accepts (nested "/*\n*/") = false := by kernel_rfl

example : run ops initial (.value .undef) [.next true (.index (.field "x")),
    .group,.next false (.index (.field "z"))] = some (.typeError,initial) := by kernel_rfl
example : run ops initial (.value .undef) [.next true (.index (.field "x")),
    .next false (.index (.field "z"))] = some (.normal .undef,initial) := by kernel_rfl
example : run ops (skippedHeap 2) (.value .undef)
    [.next true (.index (.field "x")),.group,.next false (.apply .increment)] =
      some (.typeError,record (put (skippedHeap 2) "x" (GeneratorMeta.num 3)) .increment) :=
  by kernel_rfl


end JsProof.Test262.ChainFlow.Tests

#print axioms JsProof.Test262.ChainFlow.Place
#print axioms JsProof.Test262.ChainFlow.Place.thisValue
#print axioms JsProof.Test262.ChainFlow.Place.cutOff
#print axioms JsProof.Test262.ChainFlow.Place.group
#print axioms JsProof.Test262.ChainFlow.Action
#print axioms JsProof.Test262.ChainFlow.Link
#print axioms JsProof.Test262.ChainFlow.Ops
#print axioms JsProof.Test262.ChainFlow.load
#print axioms JsProof.Test262.ChainFlow.perform
#print axioms JsProof.Test262.ChainFlow.Performed
#print axioms JsProof.Test262.ChainFlow.perform_iff
#print axioms JsProof.Test262.ChainFlow.step
#print axioms JsProof.Test262.ChainFlow.Step
#print axioms JsProof.Test262.ChainFlow.step_iff
#print axioms JsProof.Test262.ChainFlow.run
#print axioms JsProof.Test262.ChainFlow.Runs
#print axioms JsProof.Test262.ChainFlow.run_iff
#print axioms JsProof.Test262.ChainFlow.Runs.unique
#print axioms JsProof.Test262.ChainFlow.continuous
#print axioms JsProof.Test262.ChainFlow.after_cut
#print axioms JsProof.Test262.ChainFlow.skipped
#print axioms JsProof.Test262.ChainFlow.propagated
#print axioms JsProof.Test262.ChainFlow.group_reference
#print axioms JsProof.Test262.ChainFlow.group_after_cut
#print axioms JsProof.Test262.ChainFlow.call_receiver
#print axioms JsProof.Test262.ChainFlow.keyOf
#print axioms JsProof.Test262.ChainFlow.zero_keys
#print axioms JsProof.Test262.ChainFlow.data
#print axioms JsProof.Test262.ChainFlow.data_get
#print axioms JsProof.Test262.ChainFlow.read_optional
#print axioms JsProof.Test262.ChainFlow.writeNew
#print axioms JsProof.Test262.ChainFlow.assigned
#print axioms JsProof.Test262.ChainFlow.Body
#print axioms JsProof.Test262.ChainFlow.Event
#print axioms JsProof.Test262.ChainFlow.State
#print axioms JsProof.Test262.ChainFlow.World
#print axioms JsProof.Test262.ChainFlow.initial
#print axioms JsProof.Test262.ChainFlow.record
#print axioms JsProof.Test262.ChainFlow.fetch
#print axioms JsProof.Test262.ChainFlow.put
#print axioms JsProof.Test262.ChainFlow.get_after_put
#print axioms JsProof.Test262.ChainFlow.fresh
#print axioms JsProof.Test262.ChainFlow.role
#print axioms JsProof.Test262.ChainFlow.mark
#print axioms JsProof.Test262.ChainFlow.receiverHeap
#print axioms JsProof.Test262.ChainFlow.nestedHeap
#print axioms JsProof.Test262.ChainFlow.computedBase
#print axioms JsProof.Test262.ChainFlow.computedHeap
#print axioms JsProof.Test262.ChainFlow.computed_assignment
#print axioms JsProof.Test262.ChainFlow.absentHeap
#print axioms JsProof.Test262.ChainFlow.skippedHeap
#print axioms JsProof.Test262.ChainFlow.increment
#print axioms JsProof.Test262.ChainFlow.invoke
#print axioms JsProof.Test262.ChainFlow.Base
#print axioms JsProof.Test262.ChainFlow.Base.value
#print axioms JsProof.Test262.ChainFlow.Index
#print axioms JsProof.Test262.ChainFlow.Args
#print axioms JsProof.Test262.ChainFlow.Part
#print axioms JsProof.Test262.ChainFlow.plain
#print axioms JsProof.Test262.ChainFlow.index
#print axioms JsProof.Test262.ChainFlow.args
#print axioms JsProof.Test262.ChainFlow.ops
#print axioms JsProof.Test262.ChainFlow.style
#print axioms JsProof.Test262.ChainFlow.this_receiver
#print axioms JsProof.Test262.ChainFlow.no_increment
#print axioms JsProof.Test262.ChainFlow.longTail
#print axioms JsProof.Test262.ChainFlow.suppressed
#print axioms JsProof.Test262.ChainFlow.grouped_error
#print axioms JsProof.Test262.ChainFlow.attempted
#print axioms JsProof.Test262.ChainFlow.nested_undefined
#print axioms JsProof.Test262.ChainFlow.Setup
#print axioms JsProof.Test262.ChainFlow.Setup.prepare
#print axioms JsProof.Test262.ChainFlow.Setup.events
#print axioms JsProof.Test262.ChainFlow.Query
#print axioms JsProof.Test262.ChainFlow.Program
#print axioms JsProof.Test262.ChainFlow.agrees
#print axioms JsProof.Test262.ChainFlow.query
#print axioms JsProof.Test262.ChainFlow.Checked
#print axioms JsProof.Test262.ChainFlow.query_iff
#print axioms JsProof.Test262.ChainFlow.execute
#print axioms JsProof.Test262.ChainFlow.Series
#print axioms JsProof.Test262.ChainFlow.execute_iff
#print axioms JsProof.Test262.ChainFlow.check
#print axioms JsProof.Test262.ChainFlow.Effects
#print axioms JsProof.Test262.ChainFlow.check_iff
#print axioms JsProof.Test262.ChainFlow.no_effects
#print axioms JsProof.Test262.ChainFlow.lex
#print axioms JsProof.Test262.ChainFlow.Read.name
#print axioms JsProof.Test262.ChainFlow.Read.connector
#print axioms JsProof.Test262.ChainFlow.Read.more
#print axioms JsProof.Test262.ChainFlow.Read.path
#print axioms JsProof.Test262.ChainFlow.Read.head
#print axioms JsProof.Test262.ChainFlow.Read.expected
#print axioms JsProof.Test262.ChainFlow.Read.method
#print axioms JsProof.Test262.ChainFlow.Read.beginConst
#print axioms JsProof.Test262.ChainFlow.Read.receiver
#print axioms JsProof.Test262.ChainFlow.Read.undefA
#print axioms JsProof.Test262.ChainFlow.Read.computed
#print axioms JsProof.Test262.ChainFlow.Read.field
#print axioms JsProof.Test262.ChainFlow.Read.nested
#print axioms JsProof.Test262.ChainFlow.Read.absent
#print axioms JsProof.Test262.ChainFlow.Read.discarded
#print axioms JsProof.Test262.ChainFlow.Read.counter
#print axioms JsProof.Test262.ChainFlow.Read.script
#print axioms JsProof.Test262.ChainFlow.parse
#print axioms JsProof.Test262.ChainFlow.parse_iff
#print axioms JsProof.Test262.ChainFlow.Pass
#print axioms JsProof.Test262.ChainFlow.pass_both
#print axioms JsProof.Test262.ChainFlow.replay
#print axioms JsProof.Test262.ChainFlow.Pass.effects
