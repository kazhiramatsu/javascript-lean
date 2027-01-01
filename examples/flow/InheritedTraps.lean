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
abbrev wrapped := state + 6
abbrev child := state + 7
abbrev Field := Option JsProof.Objects.Descriptor

structure Observations where
  value : Reply
  allocation : Nat
  reader : Field
  writer : Field
  stored : Field
  own : Field
  parent : Option (Option Nat)

def readout (out : Reply) (t : World) : Observations :=
  let field := fun i k => (t.heap.node i).bind (·.own (key k))
  ⟨out,t.heap.nodes.length,field state "reader",field state "writer",
    field state "item",field child "item",(t.heap.node child).map (·.prototype)⟩

def expected (x : Val) : Observations :=
  ⟨.ok x,state + 9,some (.fresh (.object child)),some (.fresh (.object child)),
    some (.fresh x),none,some (some wrapped)⟩

def evaluateBody (r x : Val) :=
  Screen.observe m (Screen.localOnly m) 760 (Act.finishCall (execList m entry.body))
    readout ⟨initial,[Env.params entry.params [x]],r⟩

theorem allValues :
    evaluateBody = fun _ x => some (expected x) := by kernel_rfl

def inheritedTraps : Contract where
  name := "inheritedTraps"
  pre := fun h _ _ => h = initial
  post := fun _ _ args out t =>
    readout out ⟨t,[],.undef⟩ = expected (args.headD .undef)

def contracts := [inheritedTraps]

/-- The static store and load reach the parent proxy with Child as
receiver. Returning x alone could also happen if the store incorrectly
created a data property on Child. The state and own-key checks rule
that execution out. -/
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
