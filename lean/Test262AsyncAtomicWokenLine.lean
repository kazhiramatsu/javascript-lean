import Test262AsyncAtomicWake
import Test262AsyncAtomicRace
import Test262Reflexivity

/-!
The registration precedes any expiration of the same waiter. The first notification may occur before registration, between registration and expiration, or after expiration. A stale timer cannot change a completed result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicWoken
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Step Reply Record Serial Transfer)
open AtomicAgent (View)
open AtomicImmediate (area fmt inspected)
open AtomicNotify (Effect Waiter)
open AsyncAtomicNotify (sleeper notifiedText)
open AsyncAtomicAgent (Ledger message unit)
open Async (Outcome)
open AtomicWaitGate (Layout)
open AsyncAtomicExpiry (expired)

open AsyncAtomicWake (Sample Clock Measured)
open AsyncAtomicRace (Place accepted schedule project sent pending clear)
open AsyncAtomicExpiry (fire signal expires)
open AsyncAtomicNotify (WaitState add)

/-- Only the linearization order at this position matters. The count
does not expose whether an expired worker has already sent its reports. -/
inductive Order where
  | early | won | expiredFirst
  deriving Repr, Lean.ToExpr, DecidableEq

def Order.atPlace : Order → Place → Prop
  | .early,p => p = .missed
  | _,p => accepted p

def Order.count : Order → Nat
  | .won => 1
  | _ => 0

def Order.status : Order → Text
  | .won => notifiedText
  | _ => expired

def Order.effect : Order → Effect
  | .won => sent 1
  | _ => signal 1

def notify (s : WaitState S) := AtomicNotify.notify 0 0 .unlimited s

def resolve (o : Order) (s : WaitState S) : Option (Nat × WaitState S) :=
  match o with
  | .early => do
    let (n,u) := notify s
    let t ← fire 1 0 1 (add 1 0 1 u)
    pure (n,t)
  | .won => some (notify (add 1 0 1 s))
  | .expiredFirst => do
    let t ← fire 1 0 1 (add 1 0 1 s)
    pure (notify t)

structure Linear (s : WaitState S) (o : Order) (n : Nat) (t : WaitState S) : Prop where
  did : resolve o s = some (n,t)
  count : n = o.count
  empty : t.waiting 0 = []
  events : t.events = s.events ++ [o.effect]
  frame : ∀ j, j ≠ 0 → t.waiting j = s.waiting j
  state : t.extra = s.extra

theorem won (s : WaitState S) (free : s.waiting 0 = []) :
    Linear s .won 1 (notify (add 1 0 1 s)).2 := by
  have before : AsyncAtomicRace.owner 0 [1] := AsyncAtomicRace.earlier_owner .beforeFirst
  obtain ⟨count,jobs,waiting,frame,extra⟩ :=
    AsyncAtomicRace.at_cut (c := .unlimited) s free before [] rfl
  refine ⟨?_,rfl,waiting,jobs,frame,extra⟩
  have one : (notify (add 1 0 1 s)).1 = 1 := count
  exact congrArg (fun n => some (n,(notify (add 1 0 1 s)).2)) one

theorem empty (s : WaitState S) (free : s.waiting 0 = []) :
    (notify s).1 = 0 ∧ (notify s).2.waiting 0 = [] ∧
    (notify s).2.events = s.events ∧
    (∀ j, j ≠ 0 → (notify s).2.waiting j = s.waiting j) ∧
    (notify s).2.extra = s.extra := by
  have before : AsyncAtomicRace.owner 0 [] := AsyncAtomicRace.earlier_owner .missed
  obtain ⟨count,jobs,waiting,frame,extra⟩ :=
    AsyncAtomicRace.at_cut (c := .unlimited) s free before [] rfl
  exact ⟨count,waiting,jobs.trans (List.append_nil _),frame,extra⟩

theorem linear (s : WaitState S) (free : s.waiting 0 = []) (o : Order) :
    ∃ t, Linear s o o.count t := by
  cases o with
  | won => exact ⟨_,won s free⟩
  | early =>
    obtain ⟨zero,clear,events,other,state⟩ := empty s free
    obtain ⟨t,timer⟩ := expires clear 1 1
    refine ⟨t,?_,rfl,timer.empty,timer.output.trans ?_,?_,timer.state.trans state⟩
    · change (do
        let u ← fire 1 0 1 (add 1 0 1 (notify s).2)
        pure ((notify s).1,u)) = some (0,t)
      rw [timer.fire,zero]; rfl
    · rw [events]; rfl
    · exact fun j ne => (timer.others j ne).trans (other j ne)
  | expiredFirst =>
    obtain ⟨t,timer⟩ := expires free 1 1
    obtain ⟨zero,clear,events,other,state⟩ := empty t timer.empty
    refine ⟨(notify t).2,?_,rfl,clear,events.trans timer.output,?_,state.trans timer.state⟩
    · rw [resolve,timer.fire]
      change some (notify t) = some (0,(notify t).2)
      rw [← zero]
    · exact fun j ne => (other j ne).trans (timer.others j ne)

theorem Linear.stale {s t : WaitState S} (path : Linear s o n t) :
    fire 1 0 1 t = some t ∧ (notify t).1 = 0 ∧
    (notify t).2.events = t.events ∧ (notify t).2.extra = t.extra := by
  obtain ⟨zero,_,events,_,state⟩ := AsyncAtomicWoken.empty t path.empty
  exact ⟨by rw [fire,path.empty],zero,events,state⟩

theorem Linear.unique {s t u : WaitState S}
    (a : Linear s o n t) (b : Linear s o m u) : n = m ∧ t = u :=
  Prod.mk.inj (Option.some.inj (a.did.symm.trans b.did))

end JsProof.Test262.AsyncAtomicWoken
