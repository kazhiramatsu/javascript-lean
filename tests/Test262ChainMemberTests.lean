import Test262ChainMember
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ChainMember.Tests

def accepts (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false

def range (code : String) : Bool :=
  match lex code with
  | .ok t =>
    match Read.test t with
    | some (cmd,[]) => (act ChainCall.initial cmd).isSome
    | _ => false
  | _ => false

def smaller : Heritage.Expected :=
  ⟨.text [97],.text [97],.undef,.undef,.undef,3,.number (.ofNat 3)⟩

def tail (e : Heritage.Expected) :=
  ((Heritage.hierarchy ObjectBox.initial e).bind fun h => Heritage.final h e).isSome

theorem no_match : range "assert.sameValue(false,/[a-z]/?.test('0'));" = true := by kernel_rfl

theorem field_transfer : tail smaller = true := by kernel_rfl

theorem match_later : range "assert.sameValue(true,/[a-z]/?.test('3z'));" = true := by kernel_rfl

theorem bad_answer : range "assert.sameValue(false,/[a-z]/?.test('3z'));" = false := by kernel_rfl

theorem bad_flags : range "assert.sameValue(true,/[a-z]/g?.test('a'));" = false := by kernel_rfl

theorem wrong_super : tail {smaller with dot := .undef} = false := by kernel_rfl

theorem wrong_target : tail {smaller with target := .null} = false := by kernel_rfl

theorem wrong_input : tail {smaller with input := 4} = false := by kernel_rfl

def head (code : String) : Bool :=
  match lex code with
  | .ok t =>
    match Read.primitives t with
    | some (cs,[]) => (series (Receiver.setup 4 0) cs).isSome
    | _ => false
  | _ => false

theorem numeric :
    head ("assert.sameValue(4,a?.b);function fn(){return this?.a}" ++
      "assert.sameValue(8,fn.call({a:8}));assert.sameValue(undefined,'hi'?.a);" ++
      "assert.sameValue(undefined,null?.a);assert.sameValue(4,[4,5]?.[0]);assert.sameValue(2,{a:2}?.a);")
    = true := by kernel_rfl

def selector (code : String) : Bool :=
  match lex code with
  | .ok t =>
    match Read.namedExpression .asyncGenerator t with
    | some (cmd,[]) => (act ChainCall.initial cmd).isSome
    | _ => false
  | _ => false

theorem async_named :
    selector "assert.sameValue('a',(async function*a(){}?.name));" = true := by kernel_rfl

theorem async_newline :
    selector "assert.sameValue('a',(async\nfunction*a(){}?.name));" = false := by kernel_rfl

def computed (code : String) : Bool :=
  match lex code with
  | .ok t => match Read.method .computed t with
    | some [] => true
    | _ => false
  | _ => false

theorem key_changed : computed "expr(){return super['b']?.name;}" = false := by kernel_rfl

theorem receiver_changed : computed "expr(){return this['a']?.name;}" = false := by kernel_rfl


end JsProof.Test262.ChainMember.Tests

#print axioms JsProof.Test262.ChainMember.Range.Frame
#print axioms JsProof.Test262.ChainMember.Range.methods
#print axioms JsProof.Test262.ChainMember.Range.literal
#print axioms JsProof.Test262.ChainMember.Range.make
#print axioms JsProof.Test262.ChainMember.Range.Ready
#print axioms JsProof.Test262.ChainMember.Range.entered
#print axioms JsProof.Test262.ChainMember.Range.Ready.read
#print axioms JsProof.Test262.ChainMember.Range.deny
#print axioms JsProof.Test262.ChainMember.Range.primitive
#print axioms JsProof.Test262.ChainMember.Range.backend
#print axioms JsProof.Test262.ChainMember.Range.Frame.slot
#print axioms JsProof.Test262.ChainMember.Range.Frame.branded
#print axioms JsProof.Test262.ChainMember.Range.Frame.library
#print axioms JsProof.Test262.ChainMember.Range.call
#print axioms JsProof.Test262.ChainMember.Range.dispatch
#print axioms JsProof.Test262.ChainMember.Range.ops
#print axioms JsProof.Test262.ChainMember.Range.links
#print axioms JsProof.Test262.ChainMember.Range.Ready.via_exec
#print axioms JsProof.Test262.ChainMember.Range.Ready.via_chain
#print axioms JsProof.Test262.ChainMember.Range.test
#print axioms JsProof.Test262.ChainMember.Range.observed
#print axioms JsProof.Test262.ChainMember.Names.Kind
#print axioms JsProof.Test262.ChainMember.Names.Kind.name
#print axioms JsProof.Test262.ChainMember.Names.constructor
#print axioms JsProof.Test262.ChainMember.Names.parent
#print axioms JsProof.Test262.ChainMember.Names.generator
#print axioms JsProof.Test262.ChainMember.Names.make
#print axioms JsProof.Test262.ChainMember.Names.HasName
#print axioms JsProof.Test262.ChainMember.Names.assigned
#print axioms JsProof.Test262.ChainMember.Names.metadata
#print axioms JsProof.Test262.ChainMember.Names.access
#print axioms JsProof.Test262.ChainMember.Receiver.callId
#print axioms JsProof.Test262.ChainMember.Receiver.realm
#print axioms JsProof.Test262.ChainMember.Receiver.setup
#print axioms JsProof.Test262.ChainMember.Receiver.apply
#print axioms JsProof.Test262.ChainMember.Receiver.ops
#print axioms JsProof.Test262.ChainMember.Receiver.invoke
#print axioms JsProof.Test262.ChainMember.Receiver.receiver
#print axioms JsProof.Test262.ChainMember.Trail
#print axioms JsProof.Test262.ChainMember.Source
#print axioms JsProof.Test262.ChainMember.Source.get
#print axioms JsProof.Test262.ChainMember.discarded
#print axioms JsProof.Test262.ChainMember.box
#print axioms JsProof.Test262.ChainMember.read
#print axioms JsProof.Test262.ChainMember.ops
#print axioms JsProof.Test262.ChainMember.wrapped
#print axioms JsProof.Test262.ChainMember.Term
#print axioms JsProof.Test262.ChainMember.evaluate
#print axioms JsProof.Test262.ChainMember.Evaluated
#print axioms JsProof.Test262.ChainMember.evaluated_iff
#print axioms JsProof.Test262.ChainMember.Command
#print axioms JsProof.Test262.ChainMember.act
#print axioms JsProof.Test262.ChainMember.Completed
#print axioms JsProof.Test262.ChainMember.act_iff
#print axioms JsProof.Test262.ChainMember.series
#print axioms JsProof.Test262.ChainMember.Series
#print axioms JsProof.Test262.ChainMember.series_iff
#print axioms JsProof.Test262.ChainMember.Heritage.add
#print axioms JsProof.Test262.ChainMember.Heritage.added
#print axioms JsProof.Test262.ChainMember.Heritage.Site
#print axioms JsProof.Test262.ChainMember.Heritage.Site.name
#print axioms JsProof.Test262.ChainMember.Heritage.Site.key
#print axioms JsProof.Test262.ChainMember.Heritage.Site.tail
#print axioms JsProof.Test262.ChainMember.Heritage.Hierarchy
#print axioms JsProof.Test262.ChainMember.Heritage.Hierarchy.methodAt
#print axioms JsProof.Test262.ChainMember.Heritage.Hierarchy.home
#print axioms JsProof.Test262.ChainMember.Heritage.Hierarchy.create
#print axioms JsProof.Test262.ChainMember.Heritage.setup
#print axioms JsProof.Test262.ChainMember.Heritage.inherited
#print axioms JsProof.Test262.ChainMember.Heritage.from_parent
#print axioms JsProof.Test262.ChainMember.Heritage.dot_computed
#print axioms JsProof.Test262.ChainMember.Heritage.body
#print axioms JsProof.Test262.ChainMember.Heritage.invoke
#print axioms JsProof.Test262.ChainMember.Heritage.called
#print axioms JsProof.Test262.ChainMember.Heritage.forwarding
#print axioms JsProof.Test262.ChainMember.Heritage.Expected
#print axioms JsProof.Test262.ChainMember.Heritage.observe
#print axioms JsProof.Test262.ChainMember.Heritage.observe_iff
#print axioms JsProof.Test262.ChainMember.Heritage.calledAt
#print axioms JsProof.Test262.ChainMember.Heritage.hierarchy
#print axioms JsProof.Test262.ChainMember.Heritage.Inspected
#print axioms JsProof.Test262.ChainMember.Heritage.hierarchy_iff
#print axioms JsProof.Test262.ChainMember.Heritage.property
#print axioms JsProof.Test262.ChainMember.Heritage.final
#print axioms JsProof.Test262.ChainMember.Heritage.Final
#print axioms JsProof.Test262.ChainMember.Heritage.final_iff
#print axioms JsProof.Test262.ChainMember.Heritage.field_written
#print axioms JsProof.Test262.ChainMember.Program
#print axioms JsProof.Test262.ChainMember.count
#print axioms JsProof.Test262.ChainMember.Program.start
#print axioms JsProof.Test262.ChainMember.Tagged
#print axioms JsProof.Test262.ChainMember.prefixRun
#print axioms JsProof.Test262.ChainMember.execute
#print axioms JsProof.Test262.ChainMember.check
#print axioms JsProof.Test262.ChainMember.Effects
#print axioms JsProof.Test262.ChainMember.prefix_iff
#print axioms JsProof.Test262.ChainMember.check_iff
#print axioms JsProof.Test262.ChainMember.lex
#print axioms JsProof.Test262.ChainMember.Read.optional
#print axioms JsProof.Test262.ChainMember.Read.fieldCommand
#print axioms JsProof.Test262.ChainMember.Read.fieldRead
#print axioms JsProof.Test262.ChainMember.Read.brackets
#print axioms JsProof.Test262.ChainMember.Read.index
#print axioms JsProof.Test262.ChainMember.Read.declaration
#print axioms JsProof.Test262.ChainMember.Read.receiver
#print axioms JsProof.Test262.ChainMember.Read.primitives
#print axioms JsProof.Test262.ChainMember.Read.namedExpression
#print axioms JsProof.Test262.ChainMember.Read.names
#print axioms JsProof.Test262.ChainMember.Read.test
#print axioms JsProof.Test262.ChainMember.Read.comma
#print axioms JsProof.Test262.ChainMember.Read.literals
#print axioms JsProof.Test262.ChainMember.Read.subscript
#print axioms JsProof.Test262.ChainMember.Read.attributeQuery
#print axioms JsProof.Test262.ChainMember.Read.nested
#print axioms JsProof.Test262.ChainMember.Read.tag
#print axioms JsProof.Test262.ChainMember.Read.templates
#print axioms JsProof.Test262.ChainMember.Read.method
#print axioms JsProof.Test262.ChainMember.Read.hierarchy
#print axioms JsProof.Test262.ChainMember.Read.call
#print axioms JsProof.Test262.ChainMember.Read.target
#print axioms JsProof.Test262.ChainMember.Read.last
#print axioms JsProof.Test262.ChainMember.Read.classes
#print axioms JsProof.Test262.ChainMember.Read.script
#print axioms JsProof.Test262.ChainMember.parse
#print axioms JsProof.Test262.ChainMember.parse_iff
#print axioms JsProof.Test262.ChainMember.Pass
#print axioms JsProof.Test262.ChainMember.pass_both
#print axioms JsProof.Test262.ChainMember.replay
#print axioms JsProof.Test262.ChainMember.Pass.effects
#print axioms JsProof.Test262.ChainMember.Tests.no_match
#print axioms JsProof.Test262.ChainMember.Tests.field_transfer
#print axioms JsProof.Test262.ChainMember.Tests.match_later
#print axioms JsProof.Test262.ChainMember.Tests.bad_answer
#print axioms JsProof.Test262.ChainMember.Tests.bad_flags
#print axioms JsProof.Test262.ChainMember.Tests.wrong_super
#print axioms JsProof.Test262.ChainMember.Tests.wrong_target
#print axioms JsProof.Test262.ChainMember.Tests.wrong_input
#print axioms JsProof.Test262.ChainMember.Tests.numeric
#print axioms JsProof.Test262.ChainMember.Tests.async_named
#print axioms JsProof.Test262.ChainMember.Tests.async_newline
#print axioms JsProof.Test262.ChainMember.Tests.key_changed
#print axioms JsProof.Test262.ChainMember.Tests.receiver_changed
