import Test262SmClassInstalled
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmClassInstalled.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
def red : Code := ⟨[true,true,true,true,true,true,true],[114,101,100],[102,111,120]⟩
def expected : Text := [114,101,100,44,102,111,120]
def normal : Program := ⟨red,red,expected⟩
def changed : Code := {red with flags:=[true,true,true,true,true,false,true]}

example : approved normal = true := by kernel_rfl
example : approved {normal with expression:=changed} = false := by kernel_rfl
example : approved {normal with expected:=[102,111,120]} = false := by kernel_rfl
example : class1 = 17 := by kernel_rfl
example : class2 = 27 := by kernel_rfl
example : Slot.method.shared = false := by kernel_rfl
example : Slot.staticMethod.shared = true := by kernel_rfl
example : Slot.ctor.callable.constructor = true := by kernel_rfl
example : Slot.getter.callable.constructor = false := by kernel_rfl
example : Slot.staticSetter.callable.constructor = false := by kernel_rfl


def readBody (src : String) := (lex src).toOption.bind (fun ts => (code ts).map Prod.fst)
example : readBody "{constructor(){} }" = none := by kernel_rfl
example : readBody "{constructor(){constructorCalled=1;}}" = none := by kernel_rfl
example : readBody "{constructor(){constructorCalled=true;} __proto__(){getterCalled=true;}}" = none := by kernel_rfl
example : ((lex "yield\n'a';").toOption.bind yieldOne).isSome = false := by kernel_rfl
example : ((lex "yield 'a';").toOption.bind yieldOne).isSome = true := by kernel_rfl



end JsProof.Test262.SmClassInstalled.Tests

#print axioms JsProof.Test262.SmClassInstalled.piece
#print axioms JsProof.Test262.SmClassInstalled.scheme
#print axioms JsProof.Test262.SmClassInstalled.lex
#print axioms JsProof.Test262.SmClassInstalled.Slot
#print axioms JsProof.Test262.SmClassInstalled.members
#print axioms JsProof.Test262.SmClassInstalled.order
#print axioms JsProof.Test262.SmClassInstalled.declarations
#print axioms JsProof.Test262.SmClassInstalled.Slot.cell
#print axioms JsProof.Test262.SmClassInstalled.Slot.label
#print axioms JsProof.Test262.SmClassInstalled.Slot.desc
#print axioms JsProof.Test262.SmClassInstalled.Slot.kind
#print axioms JsProof.Test262.SmClassInstalled.Slot.part
#print axioms JsProof.Test262.SmClassInstalled.Slot.shared
#print axioms JsProof.Test262.SmClassInstalled.Slot.challenge
#print axioms JsProof.Test262.SmClassInstalled.Slot.offset
#print axioms JsProof.Test262.SmClassInstalled.Code
#print axioms JsProof.Test262.SmClassInstalled.Program
#print axioms JsProof.Test262.SmClassInstalled.signature
#print axioms JsProof.Test262.SmClassInstalled.bodies
#print axioms JsProof.Test262.SmClassInstalled.yieldOne
#print axioms JsProof.Test262.SmClassInstalled.code
#print axioms JsProof.Test262.SmClassInstalled.vars
#print axioms JsProof.Test262.SmClassInstalled.resetTokens
#print axioms JsProof.Test262.SmClassInstalled.compareTo
#print axioms JsProof.Test262.SmClassInstalled.deepTokens
#print axioms JsProof.Test262.SmClassInstalled.newObject
#print axioms JsProof.Test262.SmClassInstalled.base
#print axioms JsProof.Test262.SmClassInstalled.descriptor
#print axioms JsProof.Test262.SmClassInstalled.before
#print axioms JsProof.Test262.SmClassInstalled.getDescriptor
#print axioms JsProof.Test262.SmClassInstalled.attributes
#print axioms JsProof.Test262.SmClassInstalled.callTokens
#print axioms JsProof.Test262.SmClassInstalled.invoke
#print axioms JsProof.Test262.SmClassInstalled.compareFlag
#print axioms JsProof.Test262.SmClassInstalled.check
#print axioms JsProof.Test262.SmClassInstalled.checks
#print axioms JsProof.Test262.SmClassInstalled.parse
#print axioms JsProof.Test262.SmClassInstalled.globalId
#print axioms JsProof.Test262.SmClassInstalled.joinId
#print axioms JsProof.Test262.SmClassInstalled.global
#print axioms JsProof.Test262.SmClassInstalled.root
#print axioms JsProof.Test262.SmClassInstalled.cells
#print axioms JsProof.Test262.SmClassInstalled.Slot.entry
#print axioms JsProof.Test262.SmClassInstalled.symbolEntry
#print axioms JsProof.Test262.SmClassInstalled.ordinary
#print axioms JsProof.Test262.SmClassInstalled.membersOf
#print axioms JsProof.Test262.SmClassInstalled.install
#print axioms JsProof.Test262.SmClassInstalled.Installed
#print axioms JsProof.Test262.SmClassInstalled.install_iff
#print axioms JsProof.Test262.SmClassInstalled.class1
#print axioms JsProof.Test262.SmClassInstalled.class2
#print axioms JsProof.Test262.SmClassInstalled.classes
#print axioms JsProof.Test262.SmClassInstalled.world
#print axioms JsProof.Test262.SmClassInstalled.Established
#print axioms JsProof.Test262.SmClassInstalled.world_iff
#print axioms JsProof.Test262.SmClassInstalled.Slot.target
#print axioms JsProof.Test262.SmClassInstalled.Slot.identifier
#print axioms JsProof.Test262.SmClassInstalled.identities
#print axioms JsProof.Test262.SmClassInstalled.declarations_bound
#print axioms JsProof.Test262.SmClassInstalled.write
#print axioms JsProof.Test262.SmClassInstalled.Written
#print axioms JsProof.Test262.SmClassInstalled.write_iff
#print axioms JsProof.Test262.SmClassInstalled.reset
#print axioms JsProof.Test262.SmClassInstalled.Reset
#print axioms JsProof.Test262.SmClassInstalled.reset_iff
#print axioms JsProof.Test262.SmClassInstalled.byIndex
#print axioms JsProof.Test262.SmClassInstalled.Code.lookup
#print axioms JsProof.Test262.SmClassInstalled.body
#print axioms JsProof.Test262.SmClassInstalled.construct
#print axioms JsProof.Test262.SmClassInstalled.Constructed
#print axioms JsProof.Test262.SmClassInstalled.construct_iff
#print axioms JsProof.Test262.SmClassInstalled.Constructed.effects
#print axioms JsProof.Test262.SmClassInstalled.missing
#print axioms JsProof.Test262.SmClassInstalled.Missing
#print axioms JsProof.Test262.SmClassInstalled.missing_iff
#print axioms JsProof.Test262.SmClassInstalled.parentTest
#print axioms JsProof.Test262.SmClassInstalled.prior
#print axioms JsProof.Test262.SmClassInstalled.Prior
#print axioms JsProof.Test262.SmClassInstalled.prior_iff
#print axioms JsProof.Test262.SmClassInstalled.descriptorOf
#print axioms JsProof.Test262.SmClassInstalled.DescriptorOf
#print axioms JsProof.Test262.SmClassInstalled.descriptor_iff
#print axioms JsProof.Test262.SmClassInstalled.Slot.attributes
#print axioms JsProof.Test262.SmClassInstalled.confirm
#print axioms JsProof.Test262.SmClassInstalled.Confirmed
#print axioms JsProof.Test262.SmClassInstalled.confirm_iff
#print axioms JsProof.Test262.SmClassInstalled.Slot.callable
#print axioms JsProof.Test262.SmClassInstalled.challenge_refuses
#print axioms JsProof.Test262.SmClassInstalled.call
#print axioms JsProof.Test262.SmClassInstalled.Called
#print axioms JsProof.Test262.SmClassInstalled.call_iff
#print axioms JsProof.Test262.SmClassInstalled.checkNew
#print axioms JsProof.Test262.SmClassInstalled.Challenge
#print axioms JsProof.Test262.SmClassInstalled.checkNew_iff
#print axioms JsProof.Test262.SmClassInstalled.executeCall
#print axioms JsProof.Test262.SmClassInstalled.Invoked
#print axioms JsProof.Test262.SmClassInstalled.executeCall_iff
#print axioms JsProof.Test262.SmClassInstalled.Invoked.strict
#print axioms JsProof.Test262.SmClassInstalled.again
#print axioms JsProof.Test262.SmClassInstalled.Again
#print axioms JsProof.Test262.SmClassInstalled.again_iff
#print axioms JsProof.Test262.SmClassInstalled.probe
#print axioms JsProof.Test262.SmClassInstalled.Probed
#print axioms JsProof.Test262.SmClassInstalled.probe_iff
#print axioms JsProof.Test262.SmClassInstalled.probes
#print axioms JsProof.Test262.SmClassInstalled.Probes
#print axioms JsProof.Test262.SmClassInstalled.probes_iff
#print axioms JsProof.Test262.SmClassInstalled.errors
#print axioms JsProof.Test262.SmClassInstalled.Throws
#print axioms JsProof.Test262.SmClassInstalled.Probes.checked
#print axioms JsProof.Test262.SmClassInstalled.Pause
#print axioms JsProof.Test262.SmClassInstalled.running
#print axioms JsProof.Test262.SmClassInstalled.putResult
#print axioms JsProof.Test262.SmClassInstalled.turn
#print axioms JsProof.Test262.SmClassInstalled.steps
#print axioms JsProof.Test262.SmClassInstalled.active
#print axioms JsProof.Test262.SmClassInstalled.blocked
#print axioms JsProof.Test262.SmClassInstalled.spread
#print axioms JsProof.Test262.SmClassInstalled.Spread
#print axioms JsProof.Test262.SmClassInstalled.Suspended
#print axioms JsProof.Test262.SmClassInstalled.yielded
#print axioms JsProof.Test262.SmClassInstalled.performed
#print axioms JsProof.Test262.SmClassInstalled.Spread.replay
#print axioms JsProof.Test262.SmClassInstalled.Spread.writes
#print axioms JsProof.Test262.SmClassInstalled.Code.values
#print axioms JsProof.Test262.SmClassInstalled.ready
#print axioms JsProof.Test262.SmClassInstalled.openIterator
#print axioms JsProof.Test262.SmClassInstalled.Opened
#print axioms JsProof.Test262.SmClassInstalled.open_iff
#print axioms JsProof.Test262.SmClassInstalled.Opened.inherits
#print axioms JsProof.Test262.SmClassInstalled.collect
#print axioms JsProof.Test262.SmClassInstalled.Collected
#print axioms JsProof.Test262.SmClassInstalled.collect_iff
#print axioms JsProof.Test262.SmClassInstalled.Collected.completed
#print axioms JsProof.Test262.SmClassInstalled.ops
#print axioms JsProof.Test262.SmClassInstalled.join
#print axioms JsProof.Test262.SmClassInstalled.Joined
#print axioms JsProof.Test262.SmClassInstalled.join_iff
#print axioms JsProof.Test262.SmClassInstalled.Joined.sequence
#print axioms JsProof.Test262.SmClassInstalled.finishGenerator
#print axioms JsProof.Test262.SmClassInstalled.Generated
#print axioms JsProof.Test262.SmClassInstalled.finish_iff
#print axioms JsProof.Test262.SmClassInstalled.Program.code
#print axioms JsProof.Test262.SmClassInstalled.sources
#print axioms JsProof.Test262.SmClassInstalled.runOne
#print axioms JsProof.Test262.SmClassInstalled.One
#print axioms JsProof.Test262.SmClassInstalled.one_iff
#print axioms JsProof.Test262.SmClassInstalled.run
#print axioms JsProof.Test262.SmClassInstalled.Executed
#print axioms JsProof.Test262.SmClassInstalled.run_iff
#print axioms JsProof.Test262.SmClassInstalled.Executed.in_order
#print axioms JsProof.Test262.SmClassInstalled.Executed.caught
#print axioms JsProof.Test262.SmClassInstalled.approved
#print axioms JsProof.Test262.SmClassInstalled.Runs
#print axioms JsProof.Test262.SmClassInstalled.approved_iff
#print axioms JsProof.Test262.SmClassInstalled.Pass
#print axioms JsProof.Test262.SmClassInstalled.verified
#print axioms JsProof.Test262.SmClassInstalled.Pass.replay
