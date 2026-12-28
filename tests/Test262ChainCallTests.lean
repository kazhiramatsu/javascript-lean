import Test262ChainCall
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ChainCall.Tests

def accepts (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false


def value (expr : String) : Bool :=
  match lex expr with
  | .ok ts =>
    match Read.tagged ts with
    | some (q,[]) =>
      let h := plain initial "fn7" (.arrow (.value .undef))
      (query h q).any fun t => decide (t.extra.calls.map Event.summary = [(.undef,0),(.undef,1)])
    | _ => false
  | _ => false

theorem tag : value "assert.sameValue(undefined,fn7()\u0060ok\u0060?.a);" = true := by kernel_rfl

theorem super_constructed :
    (query initial ⟨.superCall,[Read.dot "a"],.undef⟩).isSome = true := by kernel_rfl

theorem substitutions : value "assert.sameValue(undefined,fn7()\u0060\u0024\u007b1}\u0060?.a);" = false :=
  by kernel_rfl

theorem extra : value "assert.sameValue(undefined,fn7()\u0060ok\u0060?.a);x();" = false :=
  by kernel_rfl

theorem no_call : value "assert.sameValue(undefined,fn7()\u0060ok\u0060?.a());" = false :=
  by kernel_rfl

def parsesArrow (text : String) :=
  match lex text with
  | .ok t => (Read.arrow "f" t).isSome
  | _ => false

theorem arrow_line : parsesArrow "function f(){return ()\n=>{};}" = false := by kernel_rfl

theorem return_line : parsesArrow "function f(){return\n()=>{};}" = false := by kernel_rfl

theorem wrong_super :
    (query initial ⟨.superCall,[Read.dot "a"],.null⟩).isSome = false := by kernel_rfl

def sample : String :=
  "function fn(){return {a:0};};const obj={fn(){return 1;}}\n" ++
  "assert.sameValue(0,fn()?.a);assert.sameValue(undefined,fn()?.b);assert.sameValue(1,obj?.fn());" ++
  "class A{}class B extends A{constructor(){assert.sameValue(undefined,super()?.a);}}new B();" ++
  "function fn2(){return ()=>{return {a:2};};}function fn3(){return ()=>{return null;};}" ++
  "assert.sameValue(2,fn2()()?.a);assert.sameValue(undefined,fn3()()?.a);" ++
  "function fn4(){return [{a:3}];}function fn5(){return [];}" ++
  "assert.sameValue(undefined,fn4()[1]?.a);assert.sameValue(undefined,fn5()[0]?.a);" ++
  "function fn6(){return {a:{b:4}};}assert.sameValue(4,fn6().a?.b);assert.sameValue(undefined,fn6().b?.c);" ++
  "function fn7(){return ()=>{};}assert.sameValue(undefined,fn7()\u0060sample\u0060?.a);"

theorem all_segments : accepts sample = true := by kernel_rfl


end JsProof.Test262.ChainCall.Tests

#print axioms JsProof.Test262.ChainCall.Template.cells
#print axioms JsProof.Test262.ChainCall.Template.raw
#print axioms JsProof.Test262.ChainCall.Template.cooked
#print axioms JsProof.Test262.ChainCall.Template.Frozen
#print axioms JsProof.Test262.ChainCall.Template.frozen
#print axioms JsProof.Test262.ChainCall.Template.allocate
#print axioms JsProof.Test262.ChainCall.Template.built
#print axioms JsProof.Test262.ChainCall.Template.get
#print axioms JsProof.Test262.ChainCall.Template.reused
#print axioms JsProof.Test262.ChainCall.Scanner.quoted
#print axioms JsProof.Test262.ChainCall.Scanner.marker
#print axioms JsProof.Test262.ChainCall.Scanner.regexp
#print axioms JsProof.Test262.ChainCall.Scanner.scan
#print axioms JsProof.Test262.ChainCall.Scanner.lex
#print axioms JsProof.Test262.ChainCall.Scanner.template
#print axioms JsProof.Test262.ChainCall.Product
#print axioms JsProof.Test262.ChainCall.Body
#print axioms JsProof.Test262.ChainCall.Argument
#print axioms JsProof.Test262.ChainCall.Event
#print axioms JsProof.Test262.ChainCall.Memory
#print axioms JsProof.Test262.ChainCall.Store
#print axioms JsProof.Test262.ChainCall.initial
#print axioms JsProof.Test262.ChainCall.bind
#print axioms JsProof.Test262.ChainCall.lookup
#print axioms JsProof.Test262.ChainCall.bound
#print axioms JsProof.Test262.ChainCall.object
#print axioms JsProof.Test262.ChainCall.array
#print axioms JsProof.Test262.ChainCall.result
#print axioms JsProof.Test262.ChainCall.register
#print axioms JsProof.Test262.ChainCall.code
#print axioms JsProof.Test262.ChainCall.registered
#print axioms JsProof.Test262.ChainCall.plain
#print axioms JsProof.Test262.ChainCall.method
#print axioms JsProof.Test262.ChainCall.eval
#print axioms JsProof.Test262.ChainCall.enter
#print axioms JsProof.Test262.ChainCall.invoke
#print axioms JsProof.Test262.ChainCall.inputs
#print axioms JsProof.Test262.ChainCall.ops
#print axioms JsProof.Test262.ChainCall.recorded
#print axioms JsProof.Test262.ChainCall.fresh_arrow
#print axioms JsProof.Test262.ChainCall.tagged
#print axioms JsProof.Test262.ChainCall.project
#print axioms JsProof.Test262.ChainCall.merge
#print axioms JsProof.Test262.ChainCall.makeChild
#print axioms JsProof.Test262.ChainCall.Child
#print axioms JsProof.Test262.ChainCall.child_iff
#print axioms JsProof.Test262.ChainCall.construct
#print axioms JsProof.Test262.ChainCall.Constructed
#print axioms JsProof.Test262.ChainCall.construct_iff
#print axioms JsProof.Test262.ChainCall.receiver
#print axioms JsProof.Test262.ChainCall.Root
#print axioms JsProof.Test262.ChainCall.Query
#print axioms JsProof.Test262.ChainCall.Program
#print axioms JsProof.Test262.ChainCall.Program.hoisted
#print axioms JsProof.Test262.ChainCall.Program.setup
#print axioms JsProof.Test262.ChainCall.Program.obj
#print axioms JsProof.Test262.ChainCall.method_receiver
#print axioms JsProof.Test262.ChainCall.beginAt
#print axioms JsProof.Test262.ChainCall.Started
#print axioms JsProof.Test262.ChainCall.start_iff
#print axioms JsProof.Test262.ChainCall.query
#print axioms JsProof.Test262.ChainCall.Checked
#print axioms JsProof.Test262.ChainCall.query_iff
#print axioms JsProof.Test262.ChainCall.sequence
#print axioms JsProof.Test262.ChainCall.Checks
#print axioms JsProof.Test262.ChainCall.sequence_iff
#print axioms JsProof.Test262.ChainCall.Event.summary
#print axioms JsProof.Test262.ChainCall.order
#print axioms JsProof.Test262.ChainCall.trace
#print axioms JsProof.Test262.ChainCall.check
#print axioms JsProof.Test262.ChainCall.Effects
#print axioms JsProof.Test262.ChainCall.check_iff
#print axioms JsProof.Test262.ChainCall.lex
#print axioms JsProof.Test262.ChainCall.Read.returning
#print axioms JsProof.Test262.ChainCall.Read.arrow
#print axioms JsProof.Test262.ChainCall.Read.field
#print axioms JsProof.Test262.ChainCall.Read.invoke
#print axioms JsProof.Test262.ChainCall.Read.dot
#print axioms JsProof.Test262.ChainCall.Read.beginning
#print axioms JsProof.Test262.ChainCall.Read.endCheck
#print axioms JsProof.Test262.ChainCall.Read.member
#print axioms JsProof.Test262.ChainCall.Read.method
#print axioms JsProof.Test262.ChainCall.Read.superCall
#print axioms JsProof.Test262.ChainCall.Read.index
#print axioms JsProof.Test262.ChainCall.Read.nested
#print axioms JsProof.Test262.ChainCall.Read.tagged
#print axioms JsProof.Test262.ChainCall.Read.script
#print axioms JsProof.Test262.ChainCall.parse
#print axioms JsProof.Test262.ChainCall.parse_iff
#print axioms JsProof.Test262.ChainCall.Pass
#print axioms JsProof.Test262.ChainCall.pass_both
#print axioms JsProof.Test262.ChainCall.replay
#print axioms JsProof.Test262.ChainCall.Pass.effects
#print axioms JsProof.Test262.ChainCall.Tests.tag
#print axioms JsProof.Test262.ChainCall.Tests.super_constructed
#print axioms JsProof.Test262.ChainCall.Tests.substitutions
#print axioms JsProof.Test262.ChainCall.Tests.extra
#print axioms JsProof.Test262.ChainCall.Tests.no_call
#print axioms JsProof.Test262.ChainCall.Tests.arrow_line
#print axioms JsProof.Test262.ChainCall.Tests.return_line
#print axioms JsProof.Test262.ChainCall.Tests.wrong_super
#print axioms JsProof.Test262.ChainCall.Tests.all_segments
