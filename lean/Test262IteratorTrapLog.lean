import Test262IteratorTrapHandler
import ObjectReflectTrap

/-! The forwarding trap observes the method name and args[1] before
the Reflect operation. For get the forwarded receiver is the outer
proxy. No implicit fallback replaces an unknown trap invocation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorTrap
open Objects Values
open GeneratorMeta (V guarded)
open IteratorTrace (Memory Cell Response root stuck data)
open IteratorInputs (hooks)
open Assignments (ascii)

def argument : List V → Option Text
  | _ :: .primitive (.text s) :: _ => some s
  | _ :: .symbol k :: _ =>
    if k = Symbols.Constant.iterator.id then some (ascii "Symbol(Symbol.iterator)") else none
  | [_] => some (ascii "undefined")
  | _ => none

def entry (op : String) (label : Text) : V := .primitive (.text (ascii op ++ [58,32] ++ label))

def emit (h : Memory) (log : ObjectId) (op : String) (args : List V) : Option Memory := do
  let s ← argument args
  Iteration.Append.push h log [entry op s]

def Emitted (h : Memory) (log : ObjectId) (op : String) (args : List V) (z : Memory) :=
  ∃ s o n, argument args = some s ∧ h.node log = some o ∧
    Arrays.lengthOf o = some (n,true) ∧ Iteration.Append.Executes h
      (ArrayEnds.insert log n n [entry op s]).script z

theorem emitted {h log op args z} (ok : emit h log op args = some z) : Emitted h log op args z := by
  obtain ⟨s,text,ran⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨o,n,node,len,_,writes⟩ := Iteration.Append.plan ran
  exact ⟨s,o,n,text,node,len,writes⟩

abbrev actual (g : Graph) (h : Memory) (fn handler target : ObjectId) (receiver : V) :=
  fn+1 = h.nodes.length ∧ handler = g.relay.outer ∧ target = g.target ∧ receiver = .object g.proxy

def reflect (g : Graph) (h : Memory) (fn handler target : ObjectId) (k : Key)
    (receiver : V) : Option Response := do
  guard (decide (fn+1 = h.nodes.length ∧ handler = g.relay.outer ∧
    target = g.target ∧ receiver = .object g.proxy))
  let args := (Reflection.Trap.arguments root target h (.read k receiver)).1
  let t ← emit h g.relay.log "get" args
  Objects.get hooks.call t target k receiver t.nodes.length

def Reflected (g : Graph) (h : Memory) (fn handler target : ObjectId) (k : Key)
    (receiver : V) (out : Response) :=
  actual g h fn handler target receiver ∧
    ∃ args t, Reflection.Trap.arguments root target h (.read k receiver) = (args,h) ∧
      Emitted h g.relay.log "get" args t ∧ Get hooks.call t target k receiver t.nodes.length out

theorem reflected {g h fn handler target k receiver out}
    (ok : reflect g h fn handler target k receiver = some out) :
    Reflected g h fn handler target k receiver out := by
  obtain ⟨_,valid,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,logged,ran⟩ := Assign.bind_some_iff.mp rest
  exact ⟨of_decide_eq_true (guarded valid),_,t,rfl,emitted logged,get_iff.mpr ran⟩

def read (g : Graph) (h : Memory) (fn handler target : ObjectId) (k : Key) (receiver : V) :=
  (reflect g h fn handler target k receiver).getD (stuck h)

theorem read_ok {g h fn handler target k receiver out}
    (ok : read g h fn handler target k receiver = out) (valid : (data out.2).invalid = false) :
    Reflected g h fn handler target k receiver out := by
  unfold read at ok
  cases got : reflect g h fn handler target k receiver with
  | none => rw [got] at ok; cases ok; cases valid
  | some z => rw [got] at ok; cases ok; exact reflected got

def proxy (g : Graph) : Proxies.Hooks Cell :=
  {Proxies.inert with link := route g, lookup := lookup g.relay, read := read g}

end JsProof.Test262.IteratorTrap
