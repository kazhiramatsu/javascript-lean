import FlowInput

namespace UserProof
open JsProof.Flow
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 64000000

abbrev m := FlowInput.program
abbrev initial := (Module.initial m).heap
abbrev entry := m.head (by decide +kernel)

abbrev original := initial.nodes.length
abbrev wrapped := original + 2
abbrev prototypeId := Module.errorProto m .typeError
abbrev Field := Option JsProof.Objects.Descriptor

structure Observation where
  answer : Reply
  size : Nat
  firstPrototype : Option Nat
  secondPrototype : Option Nat
  originalBrand : Bool
  wrapperBrand : Bool
  message : Field
  cause : Field
  input : Field

def readout (result : Reply) (s : World) : Observation :=
  let field := fun name => (s.heap.node wrapped).bind (·.own (key name))
  ⟨result,s.heap.nodes.length,(s.heap.node original).bind (·.prototype),
    (s.heap.node wrapped).bind (·.prototype),Errors.tagged s.heap (.object original),
    Errors.tagged s.heap (.object wrapped),field "message",field "cause",field "input"⟩

def expected (x : Val) : Observation :=
  ⟨.ok (.object wrapped),original + 3,some prototypeId,some prototypeId,true,true,
    some (.data (text (ascii "input")) true false true),
    some (.data (.object original) true false true),some (.fresh x)⟩

def body (r x : Val) :=
  Screen.observe m (Screen.localOnly m) 900 (Act.finishCall (execList m entry.body))
    readout ⟨initial,[Env.params entry.params [x]],r⟩

theorem forEveryInput :
    body = fun _ x => some (expected x) := by kernel_rfl

def wrapFailure : Contract where
  name := "wrapFailure"
  pre := fun h _ _ => h = initial
  post := fun _ _ args out t =>
    readout out ⟨t,[],.undef⟩ = expected (args.headD .undef)

def contracts := [wrapFailure]

/-- The explicit rethrow preserves the wrapper. Two native brands
reside at distinct identities and the cause is the caught exception.
The proof does not observe any host diagnostic text. -/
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
