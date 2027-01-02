import FlowInput

/-!
The exported function promises precisely the observed RangeError on
zero. But it still passes zero to quotient through a function value,
contradicting the private helper's nonzero precondition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
namespace UserProof
open JsProof.Flow FlowInput Conditions

def result (args : List Val) : Reply :=
  match args.getLast? with
  | some (.primitive (.big n)) =>
    if n = 0 then .error .rangeError else .ok (big ((120 : Int).tdiv n))
  | _ => .error .typeError

def expected (h : Heap) (_ : Val) (args : List Val) (answer : Reply) (t : Heap) :=
  t = h ∧ answer = result args

def quotient := Gate.ofBool "quotient" (fun _ _ args => match args with
  | [.primitive (.big n)] => decide (n ≠ 0)
  | _ => false) expected

def applyFn := Gate.ofBool "apply" (fun _ _ args => match args with
  | [.object 1,.primitive (.big _)] => true
  | _ => false) expected

def outer := Gate.ofBool "unguarded" (fun _ _ args => match args with
  | [.primitive (.big _)] => true
  | _ => false) expected

def gates := [quotient,applyFn,outer]
def contracts := gates.map Gate.spec
def entry := 3
def issue := Issue.precondition
abbrev origin := Module.initial program
abbrev request := entryCall entry .undef [big 0]
def caller : World := ⟨origin.heap,[Env.params ["fn","x"] [.object 1,big 0]],.undef⟩
def observed (depth : Nat) :=
  inspect (JsProof.Flow.expand program) (Gate.allow program gates) depth request origin

theorem pending : observed 2 = .pending (.invoke 1 .undef [big 0]) caller := by rfl
theorem forbidden : observed 3 = .failed (.denied (.invoke 1 .undef [big 0]) caller) := by rfl

/-- With contracts erased the entry itself has the expected result.
Only checking the final answer would miss this counterexample. -/
theorem erased :
    Runs (system program) request origin (.error .rangeError) origin ∧
    outer.spec.post origin.heap .undef [big 0] (.error .rangeError) origin.heap := by
  have same : Agrees (system program) (fun _ _ => true) :=
    fun _ _ => ⟨fun _ => trivial,fun _ => rfl⟩
  have done : inspect (JsProof.Flow.expand program) (fun _ _ => true) 3 request origin =
      .returned (.error .rangeError) origin := by rfl
  obtain ⟨_,cost,_⟩ := (returned_iff same).mp done
  exact ⟨cost.runs,rfl,rfl⟩

theorem live : ∀ c ∈ contracts, c.live program := by
  intro c inside
  rcases List.mem_cons.mp inside with rfl | rest
  · apply Contract.witness (args := [big 1]) _ rfl
    intro v mem
    cases List.mem_singleton.mp mem
    trivial
  rcases List.mem_cons.mp rest with rfl | rest
  · apply Contract.witness (args := [.object 1,big 0]) _ rfl
    intro v mem
    cases mem with
    | head => exact ⟨_,rfl⟩
    | tail _ tail => cases List.mem_singleton.mp tail; trivial
  cases List.mem_singleton.mp rest
  apply Contract.witness (args := [big 0]) _ rfl
  intro v mem
  cases List.mem_singleton.mp mem
  trivial

theorem counterexample : Counterexample program contracts entry issue := by
  refine ⟨rfl,(by decide +kernel),live,program[2]'(by decide +kernel),outer.spec,origin.heap,.undef,[big 0],
    rfl,rfl,rfl,rfl,⟨.inl rfl,trivial,?_⟩,rfl,?_⟩
  · intro v mem
    cases List.mem_singleton.mp mem
    trivial
  · exact Gate.denied_call (n := 3) (gs := gates) (q := .invoke 1 .undef [big 0]) (u := caller) forbidden

end UserProof
