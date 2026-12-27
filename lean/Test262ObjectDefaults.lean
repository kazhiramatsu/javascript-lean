import Test262ObjectDefaultsParse
import Test262ObjectDefaultsIdentity

/-!
The result carries exact call semantics from Defaults together with the
fresh holder's identity at the end of each admitted call, including
parameter exceptions and invocations suspended before any generator body.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ObjectDefaults
open Values
open Defaults (Item Input Initializer Formal Callee Call Action Post Globals
  Env Status Expected Event Bound Chosen Ran Delivered Launch Completes
  Started Checked splitBind actuals lookup)

def Program.run (p : Program) : Option (List Event) := p.core.run

def Program.check (p : Program) : Bool := p.valid && p.run.isSome

def Executed (p : Program) (events : List Event) : Prop :=
  ∃ launch before globals after,
    Started p.core launch ∧ Delivered p.core launch before globals ∧
    Defaults.lookup p.owner globals = some holder ∧
    Checked p.core globals p.post after ∧ events = before ++ after

def Program.Success (p : Program) : Prop :=
  p.valid = true ∧ ∃ events, Executed p events

theorem executed {p : Program} {events} (ran : p.run = some events) :
    Executed p events := by
  obtain ⟨l,b,gs,a,start,done,post,order⟩ :=
    Defaults.completed (p := p.core) ran
  exact ⟨l,b,gs,a,start,done,preserved_call (p := p) start done,post,order⟩

theorem Executed.completed {p events} (e : Executed p events) : Completes p.core events := by
  obtain ⟨l,b,gs,a,start,done,_,post,order⟩ := e
  exact ⟨l,b,gs,a,start,done,post,order⟩

theorem Program.success {p : Program} (ok : p.check = true) : p.Success := by
  rw [check,Bool.and_eq_true] at ok
  refine ⟨ok.1,?_⟩
  cases ran : p.run with
  | none => rw [ran] at ok; cases ok.2
  | some events => exact ⟨events,executed ran⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,Program.success ok⟩
end JsProof.Test262.ObjectDefaults
