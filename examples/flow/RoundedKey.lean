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
  rounded : Field
  exact : Field
  fraction : Field

def readout (result : Reply) (s : World) : Observation :=
  let field := fun k => (s.heap.node record).bind (·.own (key k))
  ⟨result,field "9007199254740992",field "9007199254740993",field "2"⟩

def expected (x : Val) : Observation :=
  ⟨.ok x,some (.fresh x),some (.fresh (number .negZero)),
    some (.fresh (number (.ofBits 0x3fe0000000000000)))⟩

def body (r x : Val) :=
  Screen.observe m (Screen.localOnly m) 900 (Act.finishCall (execList m entry.body))
    readout ⟨initial,[Env.params entry.params [x]],r⟩

theorem forEveryInput :
    body = fun _ x => some (expected x) := by kernel_rfl

def roundedKey : Contract where
  name := "roundedKey"
  pre := fun h _ _ => h = initial
  post := fun _ _ args out t =>
    readout out ⟨t,[],.undef⟩ = expected (args.headD .undef)

def contracts := [roundedKey]

/-- The Number key is halfway between representable integers and rounds
down to the even neighbor. The BigInt key retains the low bit. Every
argument list gives back its first value or undefined, and the adjacent
property still contains negative zero after decimal underflow. -/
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
