import Test262KeyedAdderObserve

/-!
Admit fresh named variables only. User-error declarations, saved
methods, log buffers and counters cannot be rebound by this grammar.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedAdder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable (Brand Leaf Item Initial Source)
open KeyedConstructor (ErrorName)
open Keyed.Constructor (Context Origin End)
open ObjectBox (World)

def user (s : State) : Option State := do
  guard (!s.user)
  return {s with user := true}

def define (s : State) (x : String) (e : Leaf) : Option State := do
  let (v,t) ← KeyedTable.value s.env e
  bind {s with env := t} x v

def counter (s : State) : Option State := do
  guard s.logs.counter.isNone
  return {s with logs := {s.logs with counter := some 0}}

def buffer (s : State) (x : String) : Option State := do
  guard (!s.logs.buffers.contains x)
  return {s with logs := {s.logs with buffers := x::s.logs.buffers}}

def run (s : State) : Cmd → Option State
  | .user => user s
  | .variable x v => define s x v
  | .capture xs => capture s xs
  | .remember x b => remember s x b
  | .counter => counter s
  | .buffer x => buffer s x
  | .change b mod => update s b mod
  | .construct b src name raises => construct s b src name raises
  | .same c x => same s c x
  | .pair i j => pair s i j
  | .list xs => list s xs
  | .belongs x b => do
    guard (← KeyedTable.belongs s.env x b)
    return s

def Step (s z : State) : Cmd → Prop
  | .user => user s = some z
  | .variable x v => ∃ w t, KeyedTable.value s.env v = some (w,t) ∧
    bind {s with env := t} x w = some z
  | .capture xs => capture s xs = some z
  | .remember x b => remember s x b = some z
  | .counter => counter s = some z
  | .buffer x => buffer s x = some z
  | .change b mod => update s b mod = some z
  | .construct b src name raises => Constructed s b src name raises z
  | .same c x => Same s c x z
  | .pair i j => Pair s i j ∧ z = s
  | .list xs => Compared s xs z
  | .belongs x b => KeyedTable.Belongs s.env x b ∧ z = s

theorem step_sound {s z : State} {cmd : Cmd} (ok : run s cmd = some z) : Step s z cmd := by
  cases cmd with
  | «variable» =>
    obtain ⟨⟨_,_⟩,read,bind⟩ := unpack ok
    exact ⟨_,_,read,bind⟩
  | construct => exact construct_sound ok
  | same => exact same_sound ok
  | pair => exact pair_sound ok
  | list => exact list_sound ok
  | belongs =>
    obtain ⟨_,answer,rest⟩ := unpack ok
    obtain ⟨_,checked,done⟩ := unpack rest
    cases done
    cases guarded checked
    exact ⟨KeyedTable.belongs_iff.mp answer,rfl⟩
  | _ => exact ok
end JsProof.Test262.KeyedAdder
