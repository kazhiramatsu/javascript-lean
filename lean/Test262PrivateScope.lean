import Test262PrivateScopeParse
import Test262PrivateScopeInvoke
import Test262Assert

/-!
A complete script carries a state-threaded derivation for each statement.
The result of a failing private operation is checked independently from
the assertion asking for TypeError. In particular, neither a missing
input binding nor an unsupported callback can discharge assert.throws.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateScope
open Values Objects

inductive Event where
  | effect
  | same (value : Datum)
  | caught (reason : Fault)
  deriving Repr, DecidableEq

def step (w : World) : Cmd → Option (Event × World)
  | .create name cls => do return (.effect,← create w name cls)
  | .effect c => do
    let (.value _,h) ← c.invoke w.state | none
    return (.effect,w.withHeap h)
  | .same expr expected => do
    let (v,h) ← expr.observe w.state
    if Harness.same v expected then return (.same v,w.withHeap h)
    else none
  | .throws c => do
    let (.error reason,h) ← c.invoke w.state | none
    return (.caught reason,w.withHeap h)

inductive Passed (w : World) : Cmd → Event → World → Prop where
  | created : create w name cls = some next →
      Passed w (.create name cls) .effect next
  | effect : Invoked c w.state (.value d) h →
      Passed w (.effect c) .effect (w.withHeap h)
  | same : Observed w.state expr expected h →
      Passed w (.same expr expected) (.same expected) (w.withHeap h)
  | caught : Invoked c w.state (.error reason) h →
      Passed w (.throws c) (.caught reason) (w.withHeap h)

theorem passed {w c obs next} (ok : step w c = some (obs,next)) : Passed w c obs next := by
  cases c with
  | create name cls =>
    rw [step] at ok
    obtain ⟨final,created,ok⟩ := splitBind ok
    cases ok
    exact .created created
  | effect c =>
    rw [step] at ok
    obtain ⟨⟨out,h⟩,ran,ok⟩ := splitBind ok
    cases out with
    | error _ => cases ok
    | value v => cases ok; exact .effect (invoked ran)
  | same expr expected =>
    rw [step] at ok
    obtain ⟨⟨v,h⟩,ran,ok⟩ := splitBind ok
    change (if Harness.same v expected then some (Event.same v,w.withHeap h)
      else none) = some (obs,next) at ok
    split at ok
    · rename_i yes
      have eq := (Harness.same_iff _ _).mp yes
      cases eq
      cases ok
      exact .same (observed ran)
    · cases ok
  | throws c =>
    rw [step] at ok
    obtain ⟨⟨out,h⟩,ran,ok⟩ := splitBind ok
    cases out with
    | value _ => cases ok
    | error why => cases ok; exact .caught (invoked ran)

def execute (w : World) : List Cmd → Option (List Event × World)
  | [] => some ([],w)
  | c :: rest => do
    let (event,next) ← step w c
    let (tail,final) ← execute next rest
    return (event :: tail,final)

inductive Completes : World → List Cmd → List Event → World → Prop where
  | done : Completes w [] [] w
  | next : Passed w c event after → Completes after rest tail final →
      Completes w (c :: rest) (event :: tail) final

theorem completed {w cs events final} (ok : execute w cs = some (events,final)) :
    Completes w cs events final := by
  induction cs generalizing w events with
  | nil => cases ok; exact .done
  | cons c rest ih =>
    rw [execute] at ok
    obtain ⟨⟨evt,next⟩,first,ok⟩ := splitBind ok
    obtain ⟨⟨tail,after⟩,more,ok⟩ := splitBind ok
    cases ok
    exact .next (passed first) (ih more)

theorem Completes.at_cmd {w pre c post events final}
    (run : Completes w (pre ++ c :: post) events final) :
    ∃ before first evt after last, Completes w pre first before ∧
      Passed before c evt after ∧ Completes after post last final ∧
      events = first ++ evt :: last := by
  induction pre generalizing w events with
  | nil =>
    cases run with
    | next check rest => exact ⟨_,[],_,_,_,.done,check,rest,rfl⟩
  | cons a pre ih =>
    rw [List.cons_append] at run
    cases run with
    | next start rest =>
      obtain ⟨before,first,evt,after,last,left,check,right,order⟩ := ih rest
      cases order
      exact ⟨_,_ :: first,_,_,_,.next start left,check,right,rfl⟩

theorem Completes.at_throws {w pre c post events final}
    (run : Completes w (pre ++ .throws c :: post) events final) :
    ∃ before first reason h last, Completes w pre first before ∧
      Invoked c before.state (.error reason) h ∧
      Completes (before.withHeap h) post last final ∧
      events = first ++ .caught reason :: last := by
  obtain ⟨_,_,_,_,_,left,step,right,order⟩ := run.at_cmd
  cases step with
  | caught ran => exact ⟨_,_,_,_,_,left,ran,right,order⟩

theorem Completes.at_same {w pre expr expected post events final}
    (run : Completes w (pre ++ .same expr expected :: post) events final) :
    ∃ before first h last, Completes w pre first before ∧
      Observed before.state expr expected h ∧
      Completes (before.withHeap h) post last final ∧
      events = first ++ .same expected :: last := by
  obtain ⟨_,_,_,_,_,left,step,right,order⟩ := run.at_cmd
  cases step with
  | same ran => exact ⟨_,_,_,_,left,ran,right,order⟩

def Program.run (p : Program) : Option (List Event × World) := do
  let start ← p.base.start
  execute start p.cmds

def Program.check (p : Program) : Bool := p.run.isSome

def Program.success (p : Program) : Prop :=
  ∃ start events final, Ready p.base start ∧ Completes start p.cmds events final

theorem Program.sound {p : Program} (ok : p.check = true) : p.success := by
  rw [check] at ok
  cases ran : p.run with
  | none => rw [ran] at ok; cases ok
  | some out =>
    rcases out with ⟨events,final⟩
    rw [run] at ran
    obtain ⟨w,start,ok⟩ := splitBind ran
    exact ⟨w,events,final,ready start,completed ok⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.cmds.any Cmd.observed = true ∧ p.success

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : p.check = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,parsed,parsed_observation parsed,Program.sound ok⟩
end JsProof.Test262.Classes.PrivateScope
