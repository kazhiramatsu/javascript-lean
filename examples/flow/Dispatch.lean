import FlowInput

namespace UserProof
open JsProof.Flow
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 42000000

abbrev m := FlowInput.program
abbrev initial := (Module.initial m).heap
abbrev entry := m.head (by decide +kernel)

abbrev product := initial.nodes.length
abbrev handler := product + 2
abbrev factory := product + 5
abbrev inputs := product + 6
abbrev forwarded := product + 7
abbrev result := product + 8
abbrev Field := Option JsProof.Objects.Descriptor

structure Observations where
  value : Reply
  allocation : Nat
  callArgs : Field
  newArgs : Field
  callList : Bool
  newList : Bool
  item : Field
  builder : Field
  proto : Option (Option Nat)

def readout (out : Reply) (t : World) : Observations :=
  let field := fun i k => (t.heap.node i).bind (·.own (key k))
  ⟨out,t.heap.nodes.length,field handler "callArgs",field handler "newArgs",
    isArray t.heap inputs,isArray t.heap forwarded,field result "item",field result "builder",
    (t.heap.node result).map (·.prototype)⟩

def expected (x : Val) : Observations :=
  ⟨.ok (.object result),product + 9,some (.fresh (.object inputs)),
    some (.fresh (.object forwarded)),true,true,some (.fresh x),
    some (.fresh (.object factory)),some (some (product + 1))⟩

def evaluateBody (r x : Val) :=
  Screen.observe m (Screen.localOnly m) 760 (Act.finishCall (execList m entry.body))
    readout ⟨initial,[Env.params entry.params [x]],r⟩

theorem allValues :
    evaluateBody = fun _ x => some (expected x) := by kernel_rfl

def dispatch : Contract where
  name := "dispatch"
  pre := fun h _ _ => h = initial
  post := fun _ _ args out t =>
    readout out ⟨t,[],.undef⟩ = expected (args.headD .undef)

def contracts := [dispatch]

/-- The two traps receive distinct arrays and the same handler as this.
The forwarded constructor installs the original input and observes
the proxy as new.target. Its instance inherits from Product.prototype. -/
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
