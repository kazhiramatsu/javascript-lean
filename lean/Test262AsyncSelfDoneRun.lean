import Test262AsyncSelfDoneLaws

/-!
The Script evaluates to the final promise. The replacement is a distinct function, and a completed test calls the saved host once. Fuel exhaustion cannot count as quiescence.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSelfDone
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (equal same_iff returns exact_test)
open ResourceStack (gate)
open Async (Outcome Job)

def calls : List Statement → Nat
  | [] => 0
  | .invoke _ _ :: more => calls more + 1
  | _ :: more => calls more

def remaining : List (List Statement) → Nat
  | [] => 0
  | x::xs => calls x + remaining xs

def total (p : Program) := calls p.start + remaining p.chain

def run (strict : Bool) (p : Program) : Option State := do
  let (i,s) ← start strict p
  let t ← drain (resume strict p.handler) 24 s
  clean i t
  guard (total p > 0)
  guard (t.calls.length = total p)
  pure t

def Execution (strict : Bool) (t : State) (p : Program) : Prop :=
  ∃ i s, start strict p = some (i,s) ∧ Fifo (resume strict p.handler) s t ∧
    Completed i t ∧ total p > 0 ∧ t.calls.length = total p

theorem executed {strict p t} (ok : run strict p = some t) : Execution strict t p := by
  obtain ⟨⟨i,s⟩,begin,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,step,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨⟩,done,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,pos,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,size,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨i,s,begin,drained step,completed done,gate.mp pos,gate.mp size⟩

def Runs (array : Bool) (p : Program) := decide (p.handler = .record) = array ∧
  ∀ strict, ∃ t, run strict p = some t ∧ Execution strict t p

def approved (array : Bool) (p : Program) :=
  decide (decide (p.handler = .record) = array) && ((run false p).isSome && (run true p).isSome)

theorem complete {p strict} : (run strict p).isSome = true ↔
    ∃ t, run strict p = some t ∧ Execution strict t p := by
  constructor
  · intro ok
    cases eq : run strict p with
    | none => rw [eq] at ok;cases ok
    | some t => exact ⟨t,rfl,executed eq⟩
  · rintro ⟨t,eq,_⟩;rw [eq];rfl

theorem approved_iff {array p} : approved array p = true ↔ Runs array p := by
  rw [approved,Bool.and_eq_true,decide_eq_true_eq,Bool.and_eq_true]
  exact ⟨fun ⟨a,f,t⟩ => ⟨a,fun s => by cases s;exact complete.mp f;exact complete.mp t⟩,
    fun ⟨a,ok⟩ => ⟨a,complete.mpr (ok false),complete.mpr (ok true)⟩⟩

theorem observed {array p} (ok : Runs array p) (strict : Bool) :
    ∃ t, run strict p = some t ∧ t.host = [[.undef]] ∧ t.calls.length = total p ∧
      total p > 0 ∧ t.jobs.queue = [] ∧ t.jobs.unhandled = [] := by
  obtain ⟨t,eq,_,_,_,_,done,pos,num⟩ := ok.2 strict
  exact ⟨t,eq,done.2.2.1,num,pos,done.1,done.2.1⟩

end JsProof.Test262.AsyncSelfDone
