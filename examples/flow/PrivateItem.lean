import FlowInput

namespace UserProof
open JsProof.Flow
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

abbrev m := FlowInput.program
abbrev initial := (Module.initial m).heap

abbrev entry := m.head (by decide +kernel)
def item (h : Heap) :=
  Brand.find h ⟨initial.nodes.length + 6,initial.nodes.length,"item"⟩

def visible (h : Heap) :=
  (h.node (initial.nodes.length + 6)).bind (·.own (key "#item"))

def readout (out : Reply) (t : World) :=
  (out,t.heap.nodes.length,item t.heap,visible t.heap)

def expected (x : Val) : Reply × Nat × Option Brand.Slot × Option JsProof.Objects.Descriptor :=
  (.ok x,initial.nodes.length + 7,some (.field x),none)

def evaluateBody (r x : Val) :=
  Screen.observe m (Screen.localOnly m) 280 (Act.finishCall (execList m entry.body))
    readout ⟨initial,[Env.params entry.params [x]],r⟩

theorem allValues :
    evaluateBody = fun _ x => some (expected x) := by kernel_rfl

def privateItem : Contract where
  name := "privateItem"
  pre := fun h _ _ => h = initial
  post := fun h _ args out t =>
    let x := args.headD .undef
    out = .ok x ∧ t.nodes.length = h.nodes.length + 7 ∧
      item t = some (.field x) ∧ visible t = none

def contracts := [privateItem]

/-- A setter stores the value, a private method reads it through a
getter, and no ordinary property named "#item" appears. -/
theorem checked : Verified m contracts := by
  refine ⟨(by intro bad; cases bad),(by decide +kernel),.cons ⟨rfl,?_,?_⟩ .nil⟩
  · exact Contract.witness (args := []) (by intro _ mem; cases mem) rfl
  · rintro _ receiver args rfl
    have result : Screen.observe m (Screen.localOnly m) 280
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
    exact ⟨o,size,Prod.mk.inj fields⟩

end UserProof
