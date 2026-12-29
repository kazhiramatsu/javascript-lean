import ObjectContract
import ObjectContractEffects
import ObjectContractCalls
import ObjectContractDefine
import Test262Reflexivity

set_option Elab.async false
set_option maxHeartbeats 1100000
namespace JsProof.Objects.Logic.Examples

def tick (n : Nat) : Action Nat Nat := fun v => some (.normal n,v+n)
def crash (err : Nat) : Action Nat Nat := fun v => some (.throwValue (.object err),v+1)
def refuse : Action Nat Nat := fun v => some (.typeError,v+2)
def missing : Action Nat Nat := fun _ => none

example : bind (crash 5) (fun _ => missing) 1 =
    some (.throwValue (.object 5),2) := by kernel_rfl
example : handle (crash 5) missing (fun _ => tick 6) 1 =
    some (.normal 6,8) := by kernel_rfl
example : handle refuse (tick 3) (fun _ => missing) 1 = some (.normal 3,6) := by kernel_rfl
example : cleanup (crash 5) (tick 3) 1 = some (.throwValue (.object 5),5) := by kernel_rfl
example : cleanup (tick 7) (tick 3) 1 = some (.normal 7,11) := by kernel_rfl
example : cleanup (cleanup (crash 2) refuse) (crash 9) 0 =
    some (.throwValue (.object 9),4) := by kernel_rfl
example : cleanup missing (tick 2) 1 = none := by kernel_rfl
example : cleanup (crash 3) missing 1 = none := by kernel_rfl

theorem unsupported : ¬ Triple (fun _ => True) missing (fun _ _ => True) :=
  fun h => wp.unsupported (x := missing) (s := 1) rfl (h 1 trivial)

-- Verified over all incoming states. A false premise cannot make the
-- unsupported handler valid at a reachable exit.
theorem cumulative (n : Nat) :
    Triple (fun v => v = n) (bind (tick 3) tick)
      (fun c t => c = .normal 3 ∧ t = n+6) := by
  have first : Triple (fun v => v = n) (tick 3)
      (intermediate (fun a v => a = 3 ∧ v = n+3)
        (fun c t => c = .normal 3 ∧ t = n+6)) := by
    rintro _ rfl
    exact ⟨.normal 3,_,rfl,rfl,rfl⟩
  apply first.follow
  rintro _ _ ⟨rfl,rfl⟩
  exact ⟨_,_,rfl,rfl,rfl⟩

def key := Key.string [107]
def payload := Value.symbol 3
def initial (d : Descriptor) : Heap Nat :=
  ⟨[{properties := [(key,d)]},{prototype := some 0},{},{}],0⟩
def ordinary := initial (.fresh .undef)
def locked := initial (.data .undef false true true)
def active := initial (.accessor (some 2) (some 3) false true)
def invoked : Calls Nat := fun fn receiver values h =>
  if receiver == .object 1 && fn == 2 && values.isEmpty then
    (.throwValue (.object 2),{h with extra := 7})
  else if receiver == .object 1 && fn == 3 && values == [payload] then
    (.throwValue (.object 3),{h with extra := 9})
  else (.typeError,h)
def cleanupCount : Action (Heap Nat) Unit :=
  fun h => some (.normal (),{h with extra := h.extra+1})

-- An inherited write creates an own property on the receiver.
example : writeRead invoked 0 key payload 1 1 ordinary =
    some (.normal payload,ordinary.setNode 1 {prototype := some 0,properties := [(key,.fresh payload)]}) :=
  by kernel_rfl
example : writeRead invoked 0 key payload 1 1 locked =
    some (.typeError,locked) := by kernel_rfl
example : cleanup (load invoked 1 key 2) cleanupCount active =
    some (.throwValue (.object 2),{active with extra := 8}) := by kernel_rfl
example : cleanup (writeRead invoked 1 key payload 1 2) cleanupCount active =
    some (.throwValue (.object 3),{active with extra := 10}) := by kernel_rfl
example : writeRead invoked 1 key payload 1 1 active = none := by kernel_rfl

-- Reading the descriptor's value field invokes a getter before either
-- definition discovers that the target is closed.
def beforeConversion : Heap Nat :=
  ⟨[{extensible := false},
    {properties := [(Properties.Field.key .value,.accessor (some 2) none true true)]},{}],0⟩

def conversion : Properties.Hooks Nat :=
  ⟨fun f receiver vs h =>
    if f == 2 && receiver == .object 1 && vs.isEmpty then
      (.normal payload,{h with extra := h.extra+4})
    else (.typeError,h),fun _ f => f == 2⟩

def attempt (m : Properties.Method) := defineOn m conversion 1 0 key (.object 1)

def continueWithFalse (v : Value) : Action (Heap Nat) Value := fun h =>
  if v == .primitive (.flag false) then some (.normal v,{h with extra := h.extra+2}) else none

example : bind (attempt .object) continueWithFalse beforeConversion =
    some (.typeError,{beforeConversion with extra := 4}) := by kernel_rfl
example : bind (attempt .reflect) continueWithFalse beforeConversion =
    some (.normal (.primitive (.flag false)),{beforeConversion with extra := 6}) := by kernel_rfl
example : cleanup (attempt .object) cleanupCount beforeConversion =
    some (.typeError,{beforeConversion with extra := 5}) := by kernel_rfl
example : cleanup (attempt .reflect) cleanupCount beforeConversion =
    some (.normal (.primitive (.flag false)),{beforeConversion with extra := 5}) := by kernel_rfl

def push (n : Nat) (vs : List Value) : CallSequence.Argument Nat :=
  fun h => some (.normal vs,{h with extra := 10*h.extra+n})
def stop : CallSequence.Argument Nat :=
  fun h => some (.throwValue payload,{h with extra := 10*h.extra+7})
def ops : Invocation.Operations Nat where
  realm := ⟨0,fun _ => none,fun n _ _ => n⟩
  get := fun _ _ _ _ => none
  callable := fun h id => id == 2 && h.extra == 12
  call := fun h f self vs =>
    if f == 2 && self == .object 1 && vs == [.object 0,.object 1,payload] then
      some (.normal self,{h with extra := 123})
    else none

def callee : Action (Heap Nat) CallSequence.Target := pure ⟨.object 2,.object 1⟩
def spread := push 1 [.object 0,.object 1]
def single := push 2 [payload]
example : call ops callee [spread,single] ordinary =
    some (.normal (.object 1),{ordinary with extra := 123}) := by kernel_rfl
example : call ops callee [single,spread] ordinary =
    some (.typeError,{ordinary with extra := 21}) := by kernel_rfl
example : call ops callee [spread,stop,single] ordinary =
    some (.throwValue payload,{ordinary with extra := 17}) := by kernel_rfl
example : call ops callee [spread,fun _ => none,single] ordinary = none := by kernel_rfl
example : call ops (pure ⟨.object 2,.object 0⟩) [spread,single] ordinary = none := by kernel_rfl

end JsProof.Objects.Logic.Examples

#print axioms JsProof.Objects.Logic.wp.of_result
#print axioms JsProof.Objects.Logic.wp.unsupported
#print axioms JsProof.Objects.Logic.wp.bind_iff
#print axioms JsProof.Objects.Logic.Triple.bind_iff
#print axioms JsProof.Objects.Logic.Triple.consequence
#print axioms JsProof.Objects.Logic.Triple.result
#print axioms JsProof.Objects.Logic.Triple.bind
#print axioms JsProof.Objects.Logic.Triple.frame
#print axioms JsProof.Objects.Logic.Preserves.bind
#print axioms JsProof.Objects.Logic.bind_assoc
#print axioms JsProof.Objects.Logic.pure_left
#print axioms JsProof.Objects.Logic.pure_right
#print axioms JsProof.Objects.Logic.resume_at
#print axioms JsProof.Objects.Logic.wp.resume_iff
#print axioms JsProof.Objects.Logic.Triple.resume
#print axioms JsProof.Objects.Logic.Preserves.resume
#print axioms JsProof.Objects.Logic.Triple.handle
#print axioms JsProof.Objects.Logic.cleanup_result
#print axioms JsProof.Objects.Logic.cleanup_unsupported
#print axioms JsProof.Objects.Logic.cleanup_missing
#print axioms JsProof.Objects.Logic.wp.cleanup_iff
#print axioms JsProof.Objects.Logic.Triple.cleanup
#print axioms JsProof.Objects.Logic.Preserves.cleanup
#print axioms JsProof.Objects.Logic.cleanup_assoc
#print axioms JsProof.Objects.Logic.Triple.follow
#print axioms JsProof.Objects.Logic.wp.same
#print axioms JsProof.Objects.Logic.bind_chain
#print axioms JsProof.Objects.Logic.arguments_cons
#print axioms JsProof.Objects.Logic.arguments_append
#print axioms JsProof.Objects.Logic.Triple.arguments_append
#print axioms JsProof.Objects.Logic.call_eq
#print axioms JsProof.Objects.Logic.Triple.call
#print axioms JsProof.Objects.Logic.call_iff
#print axioms JsProof.Objects.Logic.assign_contract
#print axioms JsProof.Objects.Logic.read_after_write
#print axioms JsProof.Objects.Logic.preserved_lookup
#print axioms JsProof.Objects.Logic.setter_interrupts
#print axioms JsProof.Objects.Logic.getter_cleanup
#print axioms JsProof.Objects.Logic.rejected_contract
#print axioms JsProof.Objects.Logic.rejected_bind
#print axioms JsProof.Objects.Logic.rejected_cleanup
#print axioms JsProof.Objects.Logic.rejected_handle
#print axioms JsProof.Objects.Logic.Examples.unsupported
#print axioms JsProof.Objects.Logic.Examples.cumulative
