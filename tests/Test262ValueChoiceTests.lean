import Test262ValueChoice
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ValueChoice.Tests

def accepts (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false

def sample :=
  "var x;var obj={toString(){return null;},valueOf(){return null;}};"
  ++ "x=(null??0)||13;assert.sameValue(x,13);"
  ++ "x=undefined??7&11;assert.sameValue(x,3,'bits');"
  ++ "x=0??true?4:9;assert.sameValue(x,9);"
  ++ "x=null??obj??1;assert.sameValue(x,obj);"

theorem priority : accepts sample = true := by kernel_rfl

def effectsSource (first tail : String) :=
  "var x;function poison(){throw new Test262Error('unit');}"
  ++ "function morePoison(){throw 'second';}"
  ++ "x=5??poison();assert.sameValue(x,5);"
  ++ "assert.throws(Test262Error,function(){" ++ first ++ "??" ++ tail ++ ";},'early');"

theorem first_throw :
    accepts (effectsSource "undefined??poison()" "morePoison()") = true := by kernel_rfl

theorem wrong_exception :
    accepts (effectsSource "morePoison()" "poison()") = false := by kernel_rfl

theorem no_exception :
    accepts (effectsSource "0" "poison()") = false := by kernel_rfl

def runOne (source : String) :=
  accepts ("var x;x=" ++ source ++ ";assert.sameValue(x,1);")

theorem no_implicit_mixing : runOne "null??0||1" = false := by kernel_rfl
theorem no_implicit_mixing_left : runOne "true&&1??0" = false := by kernel_rfl
theorem parenthesized : runOne "(true&&1)??0" = true := by kernel_rfl
theorem nested : runOne "0?unbound:1" = false := by kernel_rfl
theorem unread_name : runOne "0?y:1" = true := by kernel_rfl
theorem read_name : runOne "1?y:1" = false := by kernel_rfl
theorem assignment : runOne "1??=0" = false := by kernel_rfl
theorem split_token : runOne "1?/**/?0" = false := by kernel_rfl
theorem exact_bits : runOne "5^4" = true := by kernel_rfl
theorem preserved_symbol :
    accepts "var x;var s=Symbol();x=s??1;assert.sameValue(x,s);" = true := by kernel_rfl
theorem distinct_symbols :
    accepts "var sym=Symbol();assert.sameValue(sym,Symbol());" = false := by kernel_rfl
theorem distinct_objects :
    accepts "var x;x={}??1;assert.sameValue(x,{});" = false := by kernel_rfl
theorem no_unsupported_tail :
    accepts "var x;assert.sameValue(0,0);x=0;" = false := by kernel_rfl
theorem no_empty_script : accepts "var x;" = false := by kernel_rfl
theorem line_after_throw :
    accepts "var x;function poison(){throw\nnew Test262Error('bad');}assert.sameValue(1,1);" = false :=
  by kernel_rfl


end JsProof.Test262.ValueChoice.Tests

#print axioms JsProof.Test262.ValueChoice.Action
#print axioms JsProof.Test262.ValueChoice.ResultOf
#print axioms JsProof.Test262.ValueChoice.nullish
#print axioms JsProof.Test262.ValueChoice.view
#print axioms JsProof.Test262.ValueChoice.right
#print axioms JsProof.Test262.ValueChoice.invert
#print axioms JsProof.Test262.ValueChoice.eval
#print axioms JsProof.Test262.ValueChoice.After
#print axioms JsProof.Test262.ValueChoice.chain_after
#print axioms JsProof.Test262.ValueChoice.Runs
#print axioms JsProof.Test262.ValueChoice.eval_iff
#print axioms JsProof.Test262.ValueChoice.deterministic
#print axioms JsProof.Test262.ValueChoice.absent
#print axioms JsProof.Test262.ValueChoice.held
#print axioms JsProof.Test262.ValueChoice.forwarded
#print axioms JsProof.Test262.ValueChoice.coalesce_keeps
#print axioms JsProof.Test262.ValueChoice.interrupted
#print axioms JsProof.Test262.ValueChoice.test
#print axioms JsProof.Test262.ValueChoice.pureInterpreter
#print axioms JsProof.Test262.ValueChoice.pure_agrees
#print axioms JsProof.Test262.ValueChoice.Bits
#print axioms JsProof.Test262.ValueChoice.Bits.op
#print axioms JsProof.Test262.ValueChoice.Atom
#print axioms JsProof.Test262.ValueChoice.Formula
#print axioms JsProof.Test262.ValueChoice.Functions
#print axioms JsProof.Test262.ValueChoice.State
#print axioms JsProof.Test262.ValueChoice.World
#print axioms JsProof.Test262.ValueChoice.Response
#print axioms JsProof.Test262.ValueChoice.getLocal
#print axioms JsProof.Test262.ValueChoice.get
#print axioms JsProof.Test262.ValueChoice.put
#print axioms JsProof.Test262.ValueChoice.get_put
#print axioms JsProof.Test262.ValueChoice.keep_other
#print axioms JsProof.Test262.ValueChoice.base
#print axioms JsProof.Test262.ValueChoice.referenceProto
#print axioms JsProof.Test262.ValueChoice.failureProto
#print axioms JsProof.Test262.ValueChoice.initial
#print axioms JsProof.Test262.ValueChoice.errorNode
#print axioms JsProof.Test262.ValueChoice.raise
#print axioms JsProof.Test262.ValueChoice.hasPrototype
#print axioms JsProof.Test262.ValueChoice.raised
#print axioms JsProof.Test262.ValueChoice.plain
#print axioms JsProof.Test262.ValueChoice.withMethods
#print axioms JsProof.Test262.ValueChoice.called
#print axioms JsProof.Test262.ValueChoice.read
#print axioms JsProof.Test262.ValueChoice.symbol_fresh
#print axioms JsProof.Test262.ValueChoice.reference
#print axioms JsProof.Test262.ValueChoice.skips_methods
#print axioms JsProof.Test262.ValueChoice.Command
#print axioms JsProof.Test262.ValueChoice.Probe
#print axioms JsProof.Test262.ValueChoice.Program
#print axioms JsProof.Test262.ValueChoice.start
#print axioms JsProof.Test262.ValueChoice.prepare
#print axioms JsProof.Test262.ValueChoice.Prepared
#print axioms JsProof.Test262.ValueChoice.prepare_iff
#print axioms JsProof.Test262.ValueChoice.step
#print axioms JsProof.Test262.ValueChoice.Done
#print axioms JsProof.Test262.ValueChoice.step_iff
#print axioms JsProof.Test262.ValueChoice.poison_once
#print axioms JsProof.Test262.ValueChoice.unreachable
#print axioms JsProof.Test262.ValueChoice.record
#print axioms JsProof.Test262.ValueChoice.run
#print axioms JsProof.Test262.ValueChoice.Acts
#print axioms JsProof.Test262.ValueChoice.run_iff
#print axioms JsProof.Test262.ValueChoice.requests
#print axioms JsProof.Test262.ValueChoice.Probe.request
#print axioms JsProof.Test262.ValueChoice.Acts.in_order
#print axioms JsProof.Test262.ValueChoice.completed
#print axioms JsProof.Test262.ValueChoice.Acts.observes
#print axioms JsProof.Test262.ValueChoice.execute
#print axioms JsProof.Test262.ValueChoice.Executed
#print axioms JsProof.Test262.ValueChoice.execute_iff
#print axioms JsProof.Test262.ValueChoice.Executed.calls
#print axioms JsProof.Test262.ValueChoice.check
#print axioms JsProof.Test262.ValueChoice.scriptResult
#print axioms JsProof.Test262.ValueChoice.Effects
#print axioms JsProof.Test262.ValueChoice.check_iff
#print axioms JsProof.Test262.ValueChoice.Scanner.piece
#print axioms JsProof.Test262.ValueChoice.Scanner.scan
#print axioms JsProof.Test262.ValueChoice.Scanner.compound
#print axioms JsProof.Test262.ValueChoice.lex
#print axioms JsProof.Test262.ValueChoice.Read.data
#print axioms JsProof.Test262.ValueChoice.Read.localName
#print axioms JsProof.Test262.ValueChoice.Read.method
#print axioms JsProof.Test262.ValueChoice.Read.atom
#print axioms JsProof.Test262.ValueChoice.Read.primary
#print axioms JsProof.Test262.ValueChoice.Read.bitop
#print axioms JsProof.Test262.ValueChoice.Read.operand
#print axioms JsProof.Test262.ValueChoice.Read.operator
#print axioms JsProof.Test262.ValueChoice.Read.peek
#print axioms JsProof.Test262.ValueChoice.Read.more
#print axioms JsProof.Test262.ValueChoice.Read.conjunction
#print axioms JsProof.Test262.ValueChoice.Read.logicalHead
#print axioms JsProof.Test262.ValueChoice.Read.logical
#print axioms JsProof.Test262.ValueChoice.Read.separated
#print axioms JsProof.Test262.ValueChoice.Read.parseExpr
#print axioms JsProof.Test262.ValueChoice.Read.expr
#print axioms JsProof.Test262.ValueChoice.Read.optionalMessage
#print axioms JsProof.Test262.ValueChoice.Read.poison
#print axioms JsProof.Test262.ValueChoice.Read.morePoison
#print axioms JsProof.Test262.ValueChoice.Read.functions
#print axioms JsProof.Test262.ValueChoice.Read.binding
#print axioms JsProof.Test262.ValueChoice.Read.same
#print axioms JsProof.Test262.ValueChoice.Read.throws
#print axioms JsProof.Test262.ValueChoice.Read.command
#print axioms JsProof.Test262.ValueChoice.Read.commands
#print axioms JsProof.Test262.ValueChoice.Read.script
#print axioms JsProof.Test262.ValueChoice.parse
#print axioms JsProof.Test262.ValueChoice.parse_iff
#print axioms JsProof.Test262.ValueChoice.Pass
#print axioms JsProof.Test262.ValueChoice.pass_both
#print axioms JsProof.Test262.ValueChoice.replay
#print axioms JsProof.Test262.ValueChoice.Pass.effects
#print axioms JsProof.Test262.ValueChoice.Tests.priority
#print axioms JsProof.Test262.ValueChoice.Tests.first_throw
#print axioms JsProof.Test262.ValueChoice.Tests.wrong_exception
#print axioms JsProof.Test262.ValueChoice.Tests.no_exception
#print axioms JsProof.Test262.ValueChoice.Tests.no_implicit_mixing
#print axioms JsProof.Test262.ValueChoice.Tests.no_implicit_mixing_left
#print axioms JsProof.Test262.ValueChoice.Tests.parenthesized
#print axioms JsProof.Test262.ValueChoice.Tests.nested
#print axioms JsProof.Test262.ValueChoice.Tests.unread_name
#print axioms JsProof.Test262.ValueChoice.Tests.read_name
#print axioms JsProof.Test262.ValueChoice.Tests.assignment
#print axioms JsProof.Test262.ValueChoice.Tests.split_token
#print axioms JsProof.Test262.ValueChoice.Tests.exact_bits
#print axioms JsProof.Test262.ValueChoice.Tests.preserved_symbol
#print axioms JsProof.Test262.ValueChoice.Tests.distinct_symbols
#print axioms JsProof.Test262.ValueChoice.Tests.distinct_objects
#print axioms JsProof.Test262.ValueChoice.Tests.no_unsupported_tail
#print axioms JsProof.Test262.ValueChoice.Tests.no_empty_script
#print axioms JsProof.Test262.ValueChoice.Tests.line_after_throw
