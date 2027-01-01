import FlowInput

namespace UserProof
open JsProof.Flow
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 42000000

abbrev m := FlowInput.program
abbrev initial := (Module.initial m).heap
abbrev entry := m.head (by decide +kernel)

abbrev state := initial.nodes.length
abbrev probe := state + 1
abbrev bound := state + 4
abbrev Field := Option JsProof.Objects.Descriptor

structure Observations where
  value : Reply
  allocation : Nat
  subject : Field
  target : Field
  boundTarget : Option Nat

def readout (out : Reply) (t : World) : Observations :=
  let field := fun k => (t.heap.node state).bind (·.own (key k))
  ⟨out,t.heap.nodes.length,field "subject",field "target",
    (boundAt t.heap bound).map (·.target)⟩

def expected (x : Val) : Observations :=
  ⟨.ok (flag true),state + 5,some (.fresh x),some (.fresh (.object probe)),some probe⟩

def evaluateBody (r x : Val) :=
  Screen.observe m (Screen.localOnly m) 760 (Act.finishCall (execList m entry.body))
    readout ⟨initial,[Env.params entry.params [x]],r⟩

theorem allValues :
    evaluateBody = fun _ x => some (expected x) := by kernel_rfl

def throughBound : Contract where
  name := "throughBound"
  pre := fun h _ _ => h = initial
  post := fun _ _ args out t =>
    readout out ⟨t,[],.undef⟩ = expected (args.headD .undef)

def contracts := [throughBound]

/-- Delegation to the bound target comes before the default test
for a primitive subject. The postcondition records the argument,
the actual receiver and the target of the bound function. -/
theorem checked : Verified m contracts := by
  refine ⟨(by intro bad; cases bad),(by decide +kernel),.cons ⟨rfl,?_,?_⟩ .nil⟩
  · exact Contract.witness (args := []) (by intro _ mem; cases mem) rfl
  · rintro _ receiver args rfl
    have computed : Screen.observe m (Screen.localOnly m) 760
        (Act.finishCall (execList m entry.body)) readout
        ⟨initial,[Env.params entry.params args],receiver⟩ =
          some (expected (args.headD .undef)) := by
      have eq (x : Val) : evaluateBody receiver x = some (expected x) := by rw [allValues]
      cases args with
      | nil => exact eq .undef
      | cons x _ => exact eq x
    exact Screen.observed (Screen.local_allowed m contracts) computed (fun _ _ observed => observed)

end UserProof
