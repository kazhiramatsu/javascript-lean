import Test262StatementPair
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StatementPair.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p

def result (s : String) (mode := false) : Option GeneratorMeta.V := do
  let .ok ts := lex s | none
  let p ← parse ts
  let (x,_) ← execute mode p
  pure (observe x)

theorem assigned : result "class C {}let a,b=92,c;b;" = some (GeneratorMeta.num 92) := by kernel_rfl
theorem carried : result "{length:7}{}" true = some (GeneratorMeta.num 7) := by kernel_rfl
theorem directive : result "function fn(){}{}" true = some (GeneratorMeta.str "use strict") := by kernel_rfl
theorem blank : result "function fn(){}{}" = some .undef := by kernel_rfl

theorem comma : result "{}() => 5, 11;" = some (GeneratorMeta.num 11) := by kernel_rfl
theorem arrowGap : test "{}()/*\n*/=>1;" = false := by kernel_rfl
theorem returnGap : test "{}()=>{return\n1;};" = false := by kernel_rfl
theorem extra : test "{}[];42;" = false := by kernel_rfl
theorem capture : test "{length:3}() => length;" = false := by kernel_rfl
theorem replaced : test "class C {}let a,b=1,a;b;" = false := by kernel_rfl
theorem sealed : test "class C {} () => {return 27;};" = true := by kernel_rfl

theorem fresh_array : test "function fn(){}[7];" = true := by kernel_rfl
theorem labelled : result "{length:8}{x:3};" = some (GeneratorMeta.num 3) := by kernel_rfl


end JsProof.Test262.StatementPair.Tests

#print axioms JsProof.Test262.StatementPair.Head
#print axioms JsProof.Test262.StatementPair.Last
#print axioms JsProof.Test262.StatementPair.Program
#print axioms JsProof.Test262.StatementPair.lex
#print axioms JsProof.Test262.StatementPair.Read.first
#print axioms JsProof.Test262.StatementPair.Read.arrow
#print axioms JsProof.Test262.StatementPair.Read.last
#print axioms JsProof.Test262.StatementPair.parse
#print axioms JsProof.Test262.StatementPair.parse_iff
#print axioms JsProof.Test262.StatementPair.Place
#print axioms JsProof.Test262.StatementPair.Place.goal
#print axioms JsProof.Test262.StatementPair.Frame
#print axioms JsProof.Test262.StatementPair.fresh
#print axioms JsProof.Test262.StatementPair.publish
#print axioms JsProof.Test262.StatementPair.published
#print axioms JsProof.Test262.StatementPair.bindFunction
#print axioms JsProof.Test262.StatementPair.local_function
#print axioms JsProof.Test262.StatementPair.global_function
#print axioms JsProof.Test262.StatementPair.reserveClass
#print axioms JsProof.Test262.StatementPair.reserveGroup
#print axioms JsProof.Test262.StatementPair.prepare
#print axioms JsProof.Test262.StatementPair.ctor
#print axioms JsProof.Test262.StatementPair.makeClass
#print axioms JsProof.Test262.StatementPair.class_link
#print axioms JsProof.Test262.StatementPair.enterClass
#print axioms JsProof.Test262.StatementPair.introduction
#print axioms JsProof.Test262.StatementPair.introduced
#print axioms JsProof.Test262.StatementPair.group
#print axioms JsProof.Test262.StatementPair.initialized
#print axioms JsProof.Test262.StatementPair.grouped
#print axioms JsProof.Test262.StatementPair.Head.slot
#print axioms JsProof.Test262.StatementPair.Head.run
#print axioms JsProof.Test262.StatementPair.Last.elements
#print axioms JsProof.Test262.StatementPair.closureCode
#print axioms JsProof.Test262.StatementPair.allocate
#print axioms JsProof.Test262.StatementPair.callable
#print axioms JsProof.Test262.StatementPair.Last.run
#print axioms JsProof.Test262.StatementPair.binds
#print axioms JsProof.Test262.StatementPair.only_empty
#print axioms JsProof.Test262.StatementPair.Place.seed
#print axioms JsProof.Test262.StatementPair.carry
#print axioms JsProof.Test262.StatementPair.Place.prior
#print axioms JsProof.Test262.StatementPair.run
#print axioms JsProof.Test262.StatementPair.observe
#print axioms JsProof.Test262.StatementPair.Ran
#print axioms JsProof.Test262.StatementPair.run_iff
#print axioms JsProof.Test262.StatementPair.Ran.deterministic
#print axioms JsProof.Test262.StatementPair.Produces
#print axioms JsProof.Test262.StatementPair.produces_iff
#print axioms JsProof.Test262.StatementPair.Action
#print axioms JsProof.Test262.StatementPair.initialValue
#print axioms JsProof.Test262.StatementPair.Head.action
#print axioms JsProof.Test262.StatementPair.Last.action
#print axioms JsProof.Test262.StatementPair.statements
#print axioms JsProof.Test262.StatementPair.appended
#print axioms JsProof.Test262.StatementPair.Ran.statements
#print axioms JsProof.Test262.StatementPair.Ran.empty_iff
#print axioms JsProof.Test262.StatementPair.Ran.keep
#print axioms JsProof.Test262.StatementPair.start
#print axioms JsProof.Test262.StatementPair.execute
#print axioms JsProof.Test262.StatementPair.Verified
#print axioms JsProof.Test262.StatementPair.verified_iff
#print axioms JsProof.Test262.StatementPair.check
#print axioms JsProof.Test262.StatementPair.Effects
#print axioms JsProof.Test262.StatementPair.check_iff
#print axioms JsProof.Test262.StatementPair.script_class
#print axioms JsProof.Test262.StatementPair.Ran.behavior
#print axioms JsProof.Test262.StatementPair.script_fn
#print axioms JsProof.Test262.StatementPair.Pass
#print axioms JsProof.Test262.StatementPair.pass_both
#print axioms JsProof.Test262.StatementPair.replay
#print axioms JsProof.Test262.StatementPair.Pass.behavior
#print axioms JsProof.Test262.StatementPair.Tests.assigned
#print axioms JsProof.Test262.StatementPair.Tests.carried
#print axioms JsProof.Test262.StatementPair.Tests.directive
#print axioms JsProof.Test262.StatementPair.Tests.blank
#print axioms JsProof.Test262.StatementPair.Tests.comma
#print axioms JsProof.Test262.StatementPair.Tests.arrowGap
#print axioms JsProof.Test262.StatementPair.Tests.returnGap
#print axioms JsProof.Test262.StatementPair.Tests.extra
#print axioms JsProof.Test262.StatementPair.Tests.capture
#print axioms JsProof.Test262.StatementPair.Tests.replaced
#print axioms JsProof.Test262.StatementPair.Tests.sealed
#print axioms JsProof.Test262.StatementPair.Tests.fresh_array
#print axioms JsProof.Test262.StatementPair.Tests.labelled
