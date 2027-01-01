import FlowInput

namespace UserProof
open JsProof.Flow
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 32000000

abbrev m := FlowInput.program
abbrev initial := (Module.initial m).heap

abbrev entry := m.head (by decide +kernel)

def field (h : Heap) (name : String) :=
  (h.node initial.nodes.length).bind (·.own (key name))

abbrev proxyId := initial.nodes.length + 4
def readout (out : Reply) (t : World) :=
  (out,t.heap.nodes.length,Proxy.link t.heap proxyId,
    field t.heap "item",field t.heap "writer",field t.heap "reader")

abbrev D := Option JsProof.Objects.Descriptor

def expected (x : Val) : Reply × Nat × Proxy.Link × D × D × D :=
  (.ok x,initial.nodes.length + 7,.revoked,
    some (.fresh x),some (.fresh (.object proxyId)),some (.fresh (.object proxyId)))

def evaluateBody (r x : Val) :=
  Screen.observe m (Screen.localOnly m) 570 (Act.finishCall (execList m entry.body))
    readout ⟨initial,[Env.params entry.params [x]],r⟩

theorem allValues :
    evaluateBody = fun _ x => some (expected x) := by kernel_rfl

def relay : Contract where
  name := "relay"
  pre := fun h _ _ => h = initial
  post := fun h _ args out t =>
    let x := args.headD .undef
    out = .ok x ∧ t.nodes.length = h.nodes.length + 7 ∧
      Proxy.link t proxyId = .revoked ∧ field t "item" = some (.fresh x) ∧
      field t "writer" = some (.fresh (.object proxyId)) ∧
      field t "reader" = some (.fresh (.object proxyId))

def contracts := [relay]

/-- For every first argument and receiver, both traps see the proxy,
the target retains the value, and the live link is gone on return. -/
theorem checked : Verified m contracts := by
  refine ⟨(by intro bad; cases bad),(by decide +kernel),.cons ⟨rfl,?_,?_⟩ .nil⟩
  · exact Contract.witness (args := []) (by intro _ mem; cases mem) rfl
  · rintro _ receiver args rfl
    have result : Screen.observe m (Screen.localOnly m) 570
        (Act.finishCall (execList m entry.body)) readout
        ⟨initial,[Env.params entry.params args],receiver⟩ =
          some (expected (args.headD .undef)) := by
      have eq (x : Val) : evaluateBody receiver x = some (expected x) := by rw [allValues]
      cases args with
      | nil => exact eq .undef
      | cons x _ => exact eq x
    refine Screen.observed (Screen.local_allowed m contracts) result ?_
    intro out t facts
    obtain ⟨o,rest⟩ := Prod.mk.inj facts
    obtain ⟨size,fields⟩ := Prod.mk.inj rest
    obtain ⟨revoked,props⟩ := Prod.mk.inj fields
    obtain ⟨item,seen⟩ := Prod.mk.inj props
    exact ⟨o,size,revoked,item,Prod.mk.inj seen⟩

end UserProof
