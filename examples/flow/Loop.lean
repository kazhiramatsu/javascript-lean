import FlowInput

/-!
Even a vacuous postcondition in a total contract requires a result.
The stack machine supplies an infinite path, independently of any
search budget. No host runtime is asked to execute this loop.
-/
set_option Elab.async false
namespace UserProof
open JsProof.Flow FlowInput Conditions

def termination : Contract where
  name := "loop"
  pre _ _ args := args = []
  post _ _ _ _ _ := True

def contracts := [termination]
def entry := 1
def issue := Issue.divergence

theorem counterexample : Counterexample program contracts entry issue := by
  have live : termination.live program :=
    Contract.witness (args := []) (fun _ mem => by cases mem) rfl
  refine ⟨rfl,(by decide +kernel),?_,VM.infiniteModule[0]'(by decide +kernel),termination,
    (Module.initial program).heap,.undef,[],rfl,rfl,rfl,rfl,
    ⟨.inl rfl,trivial,fun _ mem => by cases mem⟩,rfl,VM.infinite_program⟩
  intro c mem
  cases List.mem_singleton.mp mem
  exact live

end UserProof
