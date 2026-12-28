import Test262RegExpGroupsLast

/-! Increment the captured count, read arguments.length, subtract
one exactly in the safe range and use the resulting property key.
A postcondition on the last binding is derived from ordinary reads,
not from a special case in the callback body. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGroups
open Objects
open StringScripts (World getter)
open RegExpClosures (write localVar read_back increment incremented)
open RegExpArguments (frame)
open RegExpCallback (Action Reply)
open RegExpReplace (parameters)
open RegExpExecArguments (read Saw saw)
open Values (Text)

structure Names where
  group : String
  count : String
  last : String
  deriving Lean.ToExpr

def capture (n : Names) : Action := fun h _ args => do
  let (i,t) := frame h args
  let u ← increment t n.count
  if 0 < args.length ∧ args.length ≤ Arrays.maxLength ∧
      read u i Assign.lengthKey (.number (.ofNat args.length)) then
    let (v,w) ← StringMutation.read u i (Assign.indexKey (args.length-1))
    return (.normal .undef,write w n.last v)
  else none

theorem last_read {s : Text} {m : RegExpReplace.Material} {u : World}
    (node : u.node i = some (Arguments.visible 0 (parameters s m)))
    (small : (parameters s m).length ≤ Arrays.maxLength) :
    StringMutation.read u i (Assign.indexKey ((parameters s m).length-1)) =
      some (final s m,u) :=
  StringMutation.read_iff.mpr ⟨_,Search.own node (last_descriptor small),Read.data⟩

structure Captured (n : Names) (h : World) (s : Text) (m : RegExpReplace.Material)
    (out : Reply) : Prop where
  frame : ∃ i t u k, RegExpArguments.frame h (parameters s m) = (i,t) ∧ h.node i = none ∧
    increment t n.count = some u ∧
    localVar u n.count = some (.primitive (.number (.ofNat (k+1)))) ∧
    Saw u i Assign.lengthKey (.number (.ofNat (parameters s m).length)) ∧
    Get getter u i (Assign.indexKey ((parameters s m).length-1)) (.object i) 3
      (.normal (final s m),u) ∧ out = (.normal .undef,write u n.last (final s m))
  finalValue : localVar out.2 n.last = some (final s m)

theorem captured (ok : capture n h self (parameters s m) = some out) :
    Captured n h s m out := by
  rw [capture] at ok
  dsimp only at ok
  obtain ⟨u,inc,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨k,_,_,bumped,nodes⟩ := incremented inc
  split at rest
  next yes =>
    let args := parameters s m
    have node : u.node (frame h args).1 = some (Arguments.visible 0 args) := by
      rw [Heap.node,nodes]
      exact h.node_allocate (Arguments.visible 0 args)
    have got := last_read node yes.2.1
    rw [got] at rest
    cases rest
    exact ⟨⟨_,_,u,k,rfl,h.allocate_fresh (Arguments.visible 0 args),inc,bumped,saw yes.2.2,
      StringMutation.read_iff.mp got,rfl⟩,read_back _ _ _⟩
  next => cases rest

end JsProof.Test262.RegExpGroups
