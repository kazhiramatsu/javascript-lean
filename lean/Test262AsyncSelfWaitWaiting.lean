import Test262AsyncSelfThrowInvoke
import Test262AsyncSelfDoneSetup

/-!
Private promise slots distinguish the pending assertion from the independent IIFE result. The adoption job was enqueued first. Its child is still pending, so attaching the forwarding reactions queues no work.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSelfWait
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (equal same_iff returns exact_test)
open ResourceStack (gate)
open Async (Outcome Job)
open AsyncSelfDone (void Machine Reaction encode decode reserve settle subscribe drain Fifo)
open HarnessSelf (Path resolve make readName)
open AsyncSelfDone (tail real clean Completed)
abbrev PendingState := AsyncSelfThrow.State

def request : AsyncSelfThrow.Request :=
  .pair (.localName "TypeError") (.closure .pending) none

def waiting (strict : Bool) : Option (Nat × PendingState) := do
  let h ← AsyncSelfDone.prepare strict .count
  let (id,h) := h.allocate HarnessSelf.functionObject
  let h ← HarnessSelf.declare strict "delay" (.object id) h
  let (v,t) := AsyncSelfThrow.callableThen h
  let s : PendingState := {world := AsyncSelf.bind "neverSettlingThenable" v t}
  let p ← AsyncSelfThrow.launch strict request s
  guard (property p.state.world p.promise "then" = some (.object 42))
  guard (fetch strict "$DONE" p.state.world = some (.object 37))
  let (_,u) := reserve p.state
  let registered ← subscribe p.slot .spy u
  pure (p.slot,registered)

def silent (strict : Bool) (i : Nat) (s : PendingState) : Option Unit := do
  guard (s.jobs.queue.isEmpty = true)
  guard (s.jobs.unhandled = [])
  guard (s.host = [])
  guard (s.calls = [])
  guard (fetch strict "doneCalls" s.world = some (num 0))
  match ← s.jobs.lookup i with
  | .pending [.spy] => pure ()
  | _ => none

def Silent (strict : Bool) (i : Nat) (s : PendingState) : Prop :=
  s.jobs.queue = [] ∧ s.jobs.unhandled = [] ∧
    s.host = [] ∧ s.calls = [] ∧ fetch strict "doneCalls" s.world = some (num 0) ∧
    s.jobs.lookup i = some (.pending [.spy])

theorem silent_iff {strict i s} : silent strict i s = some () ↔ Silent strict i s := by
  constructor
  · intro ok
    obtain ⟨_,q,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,r,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,h,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,l,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,c,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨p,look,wait⟩ := Assign.bind_some_iff.mp rest
    refine ⟨?_,gate.mp r,gate.mp h,gate.mp l,gate.mp c,?_⟩
    · have hit := gate.mp q
      cases eq : s.jobs.queue with
      | nil => rfl
      | cons => rw [eq] at hit; cases hit
    · cases p with
      | settled => cases wait
      | pending ks =>
        cases ks with
        | nil => cases wait
        | cons k ks =>
          cases ks with
          | nil => cases k <;> try cases wait; done
                   exact look
          | cons => cases k <;> cases wait
  · rintro ⟨q,r,h,l,c,look⟩
    rw [silent,q,r,h,l,c,look];rfl

theorem Silent.stable {strict i s} (ok : Silent strict i s)
    (step : Reaction AsyncSelfThrow.Label) (ticks : Nat) :
    drain step ticks s = some s ∧ s.jobs.lookup i = some (.pending [.spy]) := by
  refine ⟨?_,ok.2.2.2.2.2⟩
  cases ticks <;> rw [drain,ok.1] <;> rfl

def isolate (strict : Bool) (i : Nat) (s : PendingState) : Option PendingState := do
  let [(.adopt dst child,r)] := s.jobs.queue | none
  guard (i = dst)
  guard (r = void)
  let t ← AsyncSelfThrow.transfer strict (tail s []) (.adopt dst child) r
  silent strict i t
  pure t

def Prefix (strict : Bool) (i : Nat) (s t : PendingState) : Prop :=
  ∃ child, s.jobs.queue = [(.adopt i child,void)] ∧
    AsyncSelfThrow.link child i (tail s []) = some t ∧
    t.world = s.world ∧ Silent strict i t

theorem isolated {strict i s t} (ok : isolate strict i s = some t) :
    Prefix strict i s t := by
  rw [isolate] at ok
  cases q : s.jobs.queue with
  | nil => rw [q] at ok;cases ok
  | cons pair rest =>
    rw [q] at ok
    obtain ⟨k,r⟩ := pair
    cases rest with
    | cons => cases k <;> cases ok
    | nil =>
      cases k <;> try cases ok; done
      rename_i dst child
      obtain ⟨_,id,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨_,value,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨u,forward,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨⟨⟩,absent,last⟩ := Assign.bind_some_iff.mp rest
      cases last
      cases gate.mp id
      have val := gate.mp value
      subst r
      have link : AsyncSelfThrow.link child i (tail s []) = some t := forward
      refine ⟨child,q,link,?_,silent_iff.mp absent⟩
      obtain ⟨_,_,done⟩ := Assign.bind_some_iff.mp link
      cases done; rfl

end JsProof.Test262.AsyncSelfWait
