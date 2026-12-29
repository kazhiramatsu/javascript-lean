import Test262AsyncAtomicPollInputs

/-!
Each positive finite wait allocates a promise and a result object. The event order of the timeout conversions and the order of the physical waiter list are consequences of left-to-right evaluation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicPoll
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Bytes zeros)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicNotify (Effect Waiter)
open AsyncAtomicNotify (sleeper requests addAll)
open AsyncAtomicExpiry (expired)
open AtomicWaitGate (Layout)
open AsyncAtomicImmediate (Work Ledger Job unitResult arrayResult)
open Async (Outcome)

open AsyncAtomicExpiry (Arg Invocation Realm Linked prototypes record ops)
open AsyncAtomicNotify (Exposed WaitState arrived)

def Operand.calls : Operand → List Invocation
  | .one => []
  | .cast a => a.calls

theorem Issued.append {i : Nat} (ok : Issued h x i v u) :
    u.extra = h.extra ++ x.calls := by
  rw [ok.calls]
  cases x with
  | one => rw [Operand.calls,List.append_nil]; rfl
  | cast => rfl

inductive Registered : Realm → Nat → List Operand → Realm → List Exposed → Prop where
  | nil : Registered h i [] h []
  | cons : Issued h x i v u → Registered u (i+2) xs t vs →
      Registered h i (x::xs) t (v::vs)

theorem register (ok : Linked h) (i : Nat) (xs : List Operand) :
    ∃ t vs, Registered h i xs t vs := by
  induction xs generalizing h i with
  | nil => exact ⟨_,_,.nil⟩
  | cons x xs ih =>
    obtain ⟨v,u,made,ok⟩ := issue h ok x i
    obtain ⟨t,vs,tail⟩ := ih ok (i+2)
    exact ⟨_,_,.cons made tail⟩

theorem Registered.calls (path : Registered h i xs t vs) :
    t.extra = h.extra ++ xs.flatMap Operand.calls := by
  induction path with
  | nil => exact (List.append_nil _).symm
  | cons made _ ih =>
    rw [ih,made.append,List.append_assoc,List.flatMap_cons]

theorem Registered.entries (path : Registered h i xs t vs) (caller : Nat) :
    vs.map (Exposed.waiter caller) = requests caller i xs.length := by
  induction path with
  | nil => rfl
  | cons made _ ih =>
    rw [List.map_cons,ih,Exposed.waiter,made.ticket]; rfl

theorem Registered.effects {k : Kind} (path : Registered h k.first k.inputs t vs) :
    t.extra = h.extra ++ match k with
      | .single => []
      | .group _ => [⟨.object 4,.object 2,[]⟩,
        ⟨.object 5,.object 3,[.primitive (.text (ascii "number"))]⟩] := by
  rw [path.calls]
  cases k <;> rfl

def blank : WaitState Unit := ⟨(),fun _ => [],[]⟩

def enrolled (k : Kind) : WaitState Unit := addAll 0 0 k.first blank k.inputs.length

theorem Registered.installed {k : Kind}
    (path : Registered h k.first k.inputs t vs) :
    (enrolled k).waiting 0 = vs.map (Exposed.waiter 0) ∧
    (∀ key, key ≠ 0 → (enrolled k).waiting key = []) ∧
    (enrolled k).events = [] := by
  obtain ⟨active,others,none,_⟩ := arrived 0 0 k.first k.inputs.length blank
  rw [enrolled,active,path.entries]
  exact ⟨rfl,others,none⟩

end JsProof.Test262.AsyncAtomicPoll
