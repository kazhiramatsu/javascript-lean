import Test262AsyncSelfWaitWaiting

/-!
The delay function registers n empty then handlers. Each pass job propagates the identical completion into a fresh child. The delay's result must still be adopted by the promise returned from the initial .then.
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

inductive Label where
  | runDelay (dst : Nat)
  | pass (dst : Nat)
  | adopt (dst source : Nat)
  | relay (dst discarded : Nat)
  | compare (dst : Nat)
  | finish (dst : Nat)

abbrev State := Machine Label

structure Program where
  iterations : Nat
  expected : Nat
  deriving Lean.ToExpr

def attach (source : Nat) (kind : Nat → Label) (s : State) : Option (Nat × State) := do
  let (i,t) := reserve s
  let u ← subscribe source (kind i) t
  pure (i,u)

def begin (strict : Bool) (h : World) : Option (Nat × State) := do
  let (i,s) := reserve (α := Label) {world := h}
  let t ← settle i void s
  let .object id ← fetch strict "delay" h | none
  let fn ← h.node id
  guard (fn.prototype = some 27)
  let (j,u) ← attach i .runDelay t
  let (k,v) ← attach j .compare u
  guard (fetch strict "realDone" h = some (.object 43))
  attach k .finish v

def links : Nat → Nat → State → Option (Nat × State)
  | 0,i,s => some (i,s)
  | n+1,i,s => do
    let (j,t) ← attach i .pass s
    links n j t

inductive Links : Nat → Nat → State → Nat → State → Prop where
  | nil : Links 0 i s i s
  | cons (mark : attach i .pass s = some (j,t)) (rest : Links n j t k u) :
      Links (n+1) i s k u

theorem linked {n i s k u} (ok : links n i s = some (k,u)) :
    Links n i s k u := by
  induction n generalizing i s with
  | zero => cases ok; exact .nil
  | succ n ih =>
    obtain ⟨⟨j,t⟩,first,last⟩ := Assign.bind_some_iff.mp ok
    exact .cons first (ih last)

theorem Links.unchanged {n i s k u} (ok : Links n i s k u) :
    u.world = s.world ∧ u.calls = s.calls ∧ u.host = s.host := by
  induction ok with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons first _ ih =>
    obtain ⟨_,sub,done⟩ := Assign.bind_some_iff.mp first
    obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp sub
    cases done; cases rest
    exact ih

def delay (strict : Bool) (n dst : Nat) (s : State) : Option State := do
  let ctor ← fetch strict "Promise" s.world
  guard (property s.world ctor "resolve" = some (.object 40))
  guard (property s.world (.object 39) "then" = some (.object 42))
  let (i,t) := reserve s
  let u ← settle i void t
  let (later,v) ← links n i u
  pure {v with jobs := {v.jobs with queue := v.jobs.queue ++ [(.adopt dst later,void)]}}

theorem registered {strict n dst s t} (ok : delay strict n dst s = some t) :
    ∃ u later v, settle (reserve s).1 void (reserve s).2 = some u ∧
      Links n (reserve s).1 u later v ∧
      t.jobs.queue = v.jobs.queue ++ [(.adopt dst later,void)] := by
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,seed,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨j,v⟩,chain,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨u,j,v,seed,linked chain,rfl⟩

def resume (strict : Bool) (p : Program) : Reaction Label := fun k r s => do
  match k with
  | .runDelay dst => delay strict p.iterations dst s
  | .pass dst => settle dst r s
  | .adopt dst source =>
    let (unused,t) := reserve s
    subscribe source (.relay dst unused) t
  | .relay dst unused =>
    let t ← settle dst r s
    settle unused void t
  | .compare dst =>
    guard (r = void)
    let count ← fetch strict "doneCalls" s.world
    guard (returns .same count (num p.expected))
    settle dst void s
  | .finish dst =>
    guard (r = void)
    settle dst void (← real strict s)

theorem identity (strict p dst r s) :
    resume strict p (.pass dst) r s = settle dst r s := rfl

theorem comparison {strict p dst r s t} (ok : resume strict p (.compare dst) r s = some t) :
    r = void ∧ fetch strict "doneCalls" s.world = some (num p.expected) ∧
      settle dst void s = some t := by
  obtain ⟨_,ready,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨v,got,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,test,last⟩ := Assign.bind_some_iff.mp rest
  exact ⟨gate.mp ready,got.trans (congrArg some ((same_iff _ _).mp (gate.mp test))),last⟩

end JsProof.Test262.AsyncSelfWait
