import Test262AsyncSelfThrowSyntax

/-!
The helper adopts the result of resSettlementP.then(...). The resolve function queues an adoption job, never a synchronous copy of a settlement. Both then forwarding calls have independent discarded result capabilities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSelfThrow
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

inductive Label where
  | forward (dst discarded : Nat)
  | checkReason (target : Target) (dst : Nat)
  | adopt (dst source : Nat)
  | observed (outer : Nat) (nested : Option Nat) (kind : Check) (arg : V) (rest : List Trial)
  | resume (outer : Nat) (rest : List Trial)
  | done (ignored : Nat)
  | spy

abbrev State := Machine Label

def thenObject (v : V) (h : World) : V × World :=
  let (i,t) := h.allocate {prototype := some 0,properties := [TryCatch.field "then" v]}
  (.object i,t)

def callableThen (h : World) : V × World :=
  let (fn,t) := h.allocate HarnessSelf.functionObject
  thenObject (.object fn) t

def hasMethod (h : World) (v : V) : Option Unit := do
  let .object i ← property h v "then" | none
  let fn ← h.node i
  guard (fn.prototype = some 27)

def asPromise (h : World) : V × World :=
  let (id,t) := h.allocate {prototype := some 39}
  (.object id,t)

def result (v : V) (reject : Bool) : Option Outcome := do
  let value ← encode v
  pure (if reject then .rejected value else .fulfilled value)

def construct (s : State) (r : Outcome) : Option (V × Nat × State) := do
  let (x,h) := asPromise s.world
  let (i,t) := reserve {s with world := h}
  let u ← settle i r t
  pure (x,i,u)

def link (source dst : Nat) (s : State) : Option State := do
  let (unused,t) := reserve s
  subscribe source (.forward dst unused) t

def failure (strict : Bool) (dst : Nat) (lead name : Text) (why : Reason) (s : State) :
    Option State := do
  let (e,h) ← AsyncSelf.failure strict (lead ++ message why name) s.world
  settle dst (← result e true) {s with world := h}

def classify (strict : Bool) (dst : Nat) (target : Target) (r : Outcome) (s : State) :
    Option State := do
  match ← judge target s.world r with
  | .ok => settle dst void s
  | .fail reason => failure strict dst target.lead target.name reason s

def adopt (dst received : Nat) (target : Target) (s : State) : Option State := do
  let (child,t) := reserve s
  let u ← subscribe received (.checkReason target child) t
  pure {u with jobs := {u.jobs with queue := u.jobs.queue ++ [(.adopt dst child,void)]}}

def transfer (strict : Bool) (s : State) (label : Label) (r : Outcome) : Option State :=
  match label with
  | .forward dst unused => do
    let t ← settle dst r s
    settle unused void t
  | .checkReason target dst => classify strict dst target r s
  | .adopt dst source => do
    guard (r = void)
    link source dst s
  | _ => none

theorem linked {source dst s t} (ok : link source dst s = some t) :
    t.calls = s.calls ∧ t.host = s.host ∧
    (t.jobs.queue = s.jobs.queue ∨
      ∃ r, t.jobs.queue = s.jobs.queue ++ [(.forward dst s.jobs.fresh,r)]) := by
  obtain ⟨j,sub,last⟩ := Assign.bind_some_iff.mp ok
  cases last
  have notInline := Async.State.no_inline sub
  exact ⟨rfl,rfl,notInline⟩

theorem adopting {dst received target s t} (ok : adopt dst received target s = some t) :
    ∃ child u, (reserve s).1 = child ∧
      subscribe received (.checkReason target child) (reserve s).2 = some u ∧
      t.jobs.queue = u.jobs.queue ++ [(.adopt dst child,void)] ∧
      t.jobs.table = u.jobs.table ∧ t.host = u.host := by
  obtain ⟨u,sub,last⟩ := Assign.bind_some_iff.mp ok
  cases last
  exact ⟨_,u,rfl,sub,rfl,rfl,rfl⟩

theorem pending_stays {dst received target s t}
    (ok : adopt dst received target s = some t)
    (lt : received < s.jobs.fresh)
    (noneYet : s.jobs.lookup received = some (.pending [])) :
    t.jobs.lookup received = some (.pending [(.checkReason target s.jobs.fresh)]) ∧
    t.jobs.queue = s.jobs.queue ++ [(.adopt dst s.jobs.fresh,void)] := by
  obtain ⟨u,sub,last⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨j,eq,done⟩ := Assign.bind_some_iff.mp sub
  have pend := (s.jobs.alloc_preserves _ lt).trans noneYet
  rw [Async.State.subscribe_pending pend] at eq
  cases eq; cases done; cases last
  exact ⟨s.jobs.alloc.put_here _ _,rfl⟩

end JsProof.Test262.AsyncSelfThrow
