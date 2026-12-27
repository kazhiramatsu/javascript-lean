import Test262SpreadRead

/-! Concrete iterator semantics for the closed fragment. Each acquisition
starts afresh, including a fresh nextCount environment. A generator starts
executing its throwing body on the first call to next, not on creation.
Effects are retained in reverse chronological order in the final cursor. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpreadScripts
open Spread

inductive Sequence where
  | array (items : List Nat)
  | custom (mode : Custom)
  | generator
  deriving Repr

structure Cursor where
  tail : List Nat := []
  count : Nat := 0
  actions : List Access := []
  deriving Repr, DecidableEq

structure Packet where
  done : Except Failure Bool
  value : Except Failure Nat

abbrev Run := Receipt Cursor Failure Nat

def Sequence.start : Sequence → Cursor
  | .array items => {tail := items}
  | .custom (.counted n _) => {count := n}
  | _ => {}

def Sequence.fuel : Sequence → Nat
  | .array items => items.length+1
  | .custom (.counted n stop) => stop - n
  | _ => 1

def Cursor.note (s : Cursor) (a : Access) : Cursor := {s with actions := a :: s.actions}

private def lookup (seq : Sequence) : Except Failure Unit :=
  match seq with
  | .custom .getterThrows => .error .test
  | .custom .getterNull => .error .typeError
  | _ => .ok ()

private def invoke (seq : Sequence) : Except Failure Unit :=
  match seq with
  | .custom .callThrows => .error .test
  | .custom .callNull => .error .typeError
  | _ => .ok ()

private def capture (seq : Sequence) : Except Failure Unit :=
  match seq with
  | .custom .captureThrows => .error .test
  | _ => .ok ()

private def advance (seq : Sequence) (s : Cursor) : Reply Cursor Failure Packet :=
  let t := s.note .advance
  match seq with
  | .array _ =>
    match t.tail with
    | [] => (.ok ⟨.ok true,.ok 0⟩,t)
    | x :: xs => (.ok ⟨.ok false,.ok x⟩,{t with tail := xs})
  | .generator | .custom .advanceThrows => (.error .test,t)
  | .custom .advanceNull => (.error .typeError,t)
  | .custom .doneThrows => (.ok ⟨.error .test,.ok 0⟩,t)
  | .custom (.valueThrows b) => (.ok ⟨.ok b,.error .test⟩,t)
  | .custom (.counted _ stop) =>
    let next := t.count+1
    (.ok ⟨.ok (decide (next = stop)),.ok next⟩,{t with count := next})
  -- No record can be acquired from any other custom sequence.
  | .custom _ => (.error .typeError,t)

def Sequence.ops (seq : Sequence) : Ops Cursor Failure Unit Unit Packet Nat where
  method s := (lookup seq,s.note .method)
  iterator s _ := (invoke seq,s.note .iterator)
  capture s _ := (capture seq,s.note .capture)
  advance s _ _ := advance seq s
  done s p := (p.done,s.note .done)
  value s p := (p.value,s.note .value)

def Sequence.run (seq : Sequence) : Option Run :=
  expand seq.ops seq.start seq.fuel

theorem Sequence.run_sound {seq : Sequence} {out : Run} (ran : seq.run = some out) :
    Expands seq.ops seq.start out := expand_sound ran

theorem lookup_null : (Sequence.custom .getterNull).run =
    some ⟨.abrupt .method .typeError,{actions := [.method]},[]⟩ := rfl

theorem invalid_result : (Sequence.custom .callNull).run =
    some ⟨.abrupt .iterator .typeError,{actions := [.iterator,.method]},[]⟩ := rfl

theorem bad_next : (Sequence.custom .captureThrows).run =
    some ⟨.abrupt .capture .test,{actions := [.capture,.iterator,.method]},[]⟩ := rfl

theorem generator_starts : Sequence.generator.run =
    some ⟨.abrupt .advance .test,{actions := [.advance,.capture,.iterator,.method]},[]⟩ := rfl

theorem next_null : (Sequence.custom .advanceNull).run =
    some ⟨.abrupt .advance .typeError,{actions := [.advance,.capture,.iterator,.method]},[]⟩ := rfl

theorem done_throws : (Sequence.custom .doneThrows).run =
    some ⟨.abrupt .done .test,{actions := [.done,.advance,.capture,.iterator,.method]},[]⟩ := rfl

theorem value_throws : (Sequence.custom (.valueThrows false)).run =
    some ⟨.abrupt .value .test,{actions := [.value,.done,.advance,.capture,.iterator,.method]},[]⟩ := rfl

theorem value_skipped : (Sequence.custom (.valueThrows true)).run =
    some ⟨.exhausted,{actions := [.done,.advance,.capture,.iterator,.method]},[]⟩ := rfl

end JsProof.Test262.SpreadScripts
