import Test262AsyncSpreadSteps

/-!
The initial argument is ignored. A suspended generator receives later inputs in request order. Yield awaits a non-thenable through a fresh native promise. The first successful handoff callback runs a further next before returning undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncSpread
open Async (Outcome)

structure Request where
  id : Nat
  argument : Item
  deriving Repr, DecidableEq

structure Reply where
  id : Nat
  value : Item
  done : Bool := false
  deriving Repr, DecidableEq

def Reply.wrapper (x : Reply) := Async.Value.object (8 + x.id)

def enqueue (first : Nat) : List Item → List Request
  | [] => []
  | x :: xs => ⟨first,x⟩ :: enqueue (first+1) xs

def Scene.first : Scene → Item
  | .record .. => undef
  | _ => .scalar (.flag false)

def Scene.inputs : Scene → List Item
  | .single xs => [literalArray 0 xs]
  | .multiple _ supplied => [literalArray 2 supplied]
  | .record _ a b c => [literalObject 2 a,literalObject 3 b,literalObject 4 c]

def Scene.initial (scene : Scene) : List Request :=
  ⟨0,scene.first⟩ :: enqueue 2 scene.inputs

inductive Tag where
  | warm (id : Nat)
  | handoff (dest : Nat)
  | check (dest : Nat)
  | recover (dest : Nat)
  | done (dest : Nat)
  deriving Repr, DecidableEq

abbrev Job := Async.Job Tag
abbrev Op := AsyncEdge.Op Tag

structure Data where
  pause : Pause
  issued : List Request
  pending : List Request
  replied : List Reply := []
  path : List Tag := []
  calls : Nat := 0
  tested : Option Bool := none
  signals : List Async.Value := []
  deriving Repr

abbrev World := AsyncEdge.World Tag Data
abbrev Transition := Option (Data × List Op)
abbrev Driver := AsyncEdge.Driver Tag Data

def awaited (fresh id : Nat) (p : Pause) : List Op :=
  [.alloc,.settle fresh (.fulfilled p.value.value),.on fresh (.warm id)]

def allocate : List Request → List Op
  | [] => []
  | _ :: rest => .alloc :: allocate rest

def subscriptions (source dest : Nat) (forward : Bool) : List Op :=
  let first := if forward then Tag.handoff dest else .check dest
  let second := if forward then Tag.recover (dest+1) else .done (dest+1)
  [.alloc,.on source first,.alloc,.on dest second]

def enter (scene : Scene) : Transition := do
  let p ← beginBody scene.literal
  let last := scene.inputs.length + 1
  let pending := scene.initial
  let ops := [.alloc] ++ awaited 1 0 p ++ allocate pending.tail ++
    subscriptions last (last+1) scene.bridge
  return ({pause := p, issued := pending, pending, calls := 1},ops)

def launch (p : Program) : Transition := do
  let selection ← AsyncDelegate.select p.form
  guard (selection = p.form.selection)
  let (d,ops) ← enter p.scene
  guard (d.calls == p.count)
  return (d,ops)

def continueQueued (fresh : Nat) (d : Data) (resolve : Op) : Transition := do
  match d.pending with
  | [] => return (d,[resolve])
  | next :: _ =>
    let p ← resume d.pause.frame next.argument
    return ({d with pause := p},resolve :: awaited fresh next.id p)

def complete (fresh : Nat) (d : Data) (id : Nat) (r : Outcome) : Transition := do
  let current :: later := d.pending | none
  guard (current.id = id ∧ r = .fulfilled d.pause.value.value)
  let item : Reply := ⟨current.id,d.pause.value,false⟩
  let ready := {d with pending := later, replied := d.replied ++ [item]}
  continueQueued fresh ready (.settle current.id (.fulfilled item.wrapper))

def delivered (d : Data) (r : Outcome) : Option Reply := do
  let item ← d.replied.getLast?
  guard (r = .fulfilled item.wrapper)
  return item

def handoff (fresh : Nat) (d : Data) (dest : Nat) (r : Outcome) : Transition := do
  let previous ← delivered d r
  guard d.pending.isEmpty
  let next : Request := ⟨fresh,previous.value⟩
  let p ← resume d.pause.frame next.argument
  let t := {d with pause := p, issued := d.issued ++ [next], pending := [next]}
  return (t,[.alloc] ++ awaited (fresh+1) fresh p ++ subscriptions fresh (fresh+2) false ++
    [.settle dest Async.unitResult])

end JsProof.Test262.AsyncSpread
