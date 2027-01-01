import FlowInput

namespace UserProof
open JsProof.Flow
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 64000000

abbrev m := FlowInput.program
abbrev initial := (Module.initial m).heap
abbrev entry := m.head (by decide +kernel)

abbrev record := initial.nodes.length
abbrev Field := Option JsProof.Objects.Descriptor

structure Observation where
  answer : Reply
  order : Field
  symbol : Field
  textAlias : Field

def readout (result : Reply) (s : World) : Observation :=
  let field := fun key => (s.heap.node record).bind (·.own key)
  ⟨result,field (key "order"),field tagKey,field (key "Symbol(Symbol.toStringTag)")⟩

def expected (x : Val) : Observation :=
  ⟨.ok (.object record),some (.fresh (text (ascii "rhs-string"))),some (.fresh x),none⟩

def body (r x : Val) :=
  Screen.observe m (Screen.localOnly m) 900 (Act.finishCall (execList m entry.body))
    readout ⟨initial,[Env.params entry.params [x]],r⟩

theorem forEveryInput :
    body = fun _ x => some (expected x) := by kernel_rfl

def keyedInput : Contract where
  name := "keyedInput"
  pre := fun h _ _ => h = initial
  post := fun _ _ args out t =>
    readout out ⟨t,[],.undef⟩ = expected (args.headD .undef)

def contracts := [keyedInput]

/-- A late ToPropertyKey observes the right-hand side and appends its
string hint exactly once. The stored property has the identity of the
returned symbol. No coercion or comparison of the argument is needed. -/
theorem checked : Verified m contracts := by
  refine ⟨(by intro bad; cases bad),(by decide +kernel),.cons ⟨rfl,?_,?_⟩ .nil⟩
  · exact Contract.witness (args := []) (by intro _ mem; cases mem) rfl
  · rintro _ receiver args rfl
    have computed : Screen.observe m (Screen.localOnly m) 900
        (Act.finishCall (execList m entry.body)) readout
        ⟨initial,[Env.params entry.params args],receiver⟩ =
          some (expected (args.headD .undef)) := by
      have result (x : Val) : body receiver x = some (expected x) := by rw [forEveryInput]
      cases args with
      | nil => exact result .undef
      | cons x _ => exact result x
    exact Screen.observed (Screen.local_allowed m contracts) computed (fun _ _ eq => eq)

end UserProof
