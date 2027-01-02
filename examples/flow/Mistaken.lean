import FlowInput

/-!
Use the same linked program as Linked.lean. An alternative declaration
for safe claims that its result is the input. At 1n the real call goes
through apply and the imported quotient and returns 120n.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
namespace UserProof
open JsProof.Flow FlowInput Conditions

def mistaken := bigint "linked.mjs:safe" (fun _ => True) (fun x => x)
def quotient := bigint "ratio.mjs:quotient" (fun x => x ≠ 0) (fun x => (120 : Int).tdiv x)
def applyFn : Contract where
  name := "invoke.mjs:apply"
  pre _ _ args := ∃ x, args = [.object 2,big x] ∧ x ≠ 0
  post h _ args out t := t = h ∧ ∀ x, args = [.object 2,big x] →
    out = .ok (big ((120 : Int).tdiv x))

def contracts := [mistaken,quotient,applyFn]
def entry := 1
def issue := Issue.postcondition
abbrev origin := Module.initial program
abbrev request := entryCall entry .undef [big 1]

theorem actual : Runs (system program) request origin (.ok (big 120)) origin := by
  have same : Agrees (system program) (fun _ _ => true) :=
    fun _ _ => ⟨fun _ => trivial,fun _ => rfl⟩
  have result : inspect (JsProof.Flow.expand program) (fun _ _ => true) 3 request origin =
      .returned (.ok (big 120)) origin := by rfl
  obtain ⟨_,cost,_⟩ := (returned_iff same).mp result
  exact cost.runs

theorem live : ∀ c ∈ contracts, c.live program := by
  intro c mem
  rcases List.mem_cons.mp mem with rfl | rest
  · exact bigint_live (z := 1) trivial
  rcases List.mem_cons.mp rest with rfl | rest
  · exact bigint_live (z := 1) (by decide)
  cases List.mem_singleton.mp rest
  refine Contract.witness (args := [.object 2,big 1]) ?_ ⟨1,rfl,by decide⟩
  intro v arg
  cases arg with
  | head => exact ⟨_,rfl⟩
  | tail _ tail => cases List.mem_singleton.mp tail; trivial

theorem counterexample : Counterexample program contracts entry issue := by
  refine ⟨rfl,(by decide +kernel),live,program[0]'(by decide +kernel),mistaken,
    origin.heap,.undef,[big 1],rfl,rfl,rfl,rfl,⟨.inl rfl,trivial,?_⟩,
    ⟨1,rfl,trivial⟩,.ok (big 120),origin,actual,?_⟩
  · intro v mem
    cases List.mem_singleton.mp mem
    trivial
  · intro post
    cases post.2 1 rfl trivial

end UserProof
