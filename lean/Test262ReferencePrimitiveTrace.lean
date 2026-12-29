import Test262ReferencePrimitiveRules

/-!
The relations carry every state between consecutive assertions. For any accepted sequence of primitive writes, the new event count and order equal the complete sequence of source bases. Future probes are never evaluated on the initial heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferencePrimitive
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor ObjectId Outcome Key)
open Objects
open Values (Number Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AnnexProperty (allowed permit)
open Compound.ArithmeticNumber (sum)


inductive Action (remote : Bool) : Bool → Heap → Step → Heap → Prop where
  | get : Fetched remote f a b h t → Action remote false h ⟨f,.read a b⟩ t
  | put : Assigned remote f n h t → Action remote true h ⟨f,.write n note⟩ t

inductive Trace (remote writing : Bool) : Heap → List Step → Heap → Prop where
  | done : Trace remote writing h [] h
  | next : Action remote writing h x s → Trace remote writing s xs t →
      Trace remote writing h (x::xs) t

variable {remote writing : Bool} {h s t : Heap} {x : Step} {xs : List Step}

theorem step_iff :
    step remote writing h x = some t ↔ Action remote writing h x t := by
  constructor
  · obtain ⟨f,op⟩ := x
    cases op <;> cases writing <;> intro ok
    · exact .get (read_iff.mp ok)
    · cases ok
    · cases ok
    · exact .put (assign_iff.mp ok)
  · intro ran
    cases ran with
    | get got => exact read_iff.mpr got
    | put wrote => exact assign_iff.mpr wrote

theorem steps_iff :
    steps remote writing h xs = some t ↔ Trace remote writing h xs t := by
  constructor
  · intro ok
    induction xs generalizing h with
    | nil => cases ok; exact .done
    | cons x xs ih =>
      obtain ⟨s,ran,ok⟩ := unpack ok
      exact .next (step_iff.mp ran) (ih ok)
  · intro path
    induction path with
    | done => rfl
    | next ran _ ih => exact repack (step_iff.mpr ran) ih

theorem Trace.unique (a : Trace remote writing h xs s) (b : Trace remote writing h xs t) :
    s = t := Option.some.inj ((steps_iff.mpr a).symm.trans (steps_iff.mpr b))

-- Trap events are stored newest first.
def trail (events : List Event) := events.map fun e => e.installed.kind

theorem Trace.order (path : Trace remote true h xs t) :
    trail t.extra.events = (xs.map Step.kind).reverse ++ trail h.extra.events := by
  induction path with
  | done => rfl
  | next seen _ ih =>
    cases seen with
    | put ok =>
      obtain ⟨_,_,_,events,_⟩ := ok
      rw [ih,events,List.map_cons,List.reverse_cons,List.append_assoc]
      rfl

theorem Trace.calls (path : Trace remote true h xs t) :
    t.extra.events.length = xs.length + h.extra.events.length := by
  induction path with
  | done => exact (Nat.zero_add _).symm
  | next seen _ ih =>
    cases seen with
    | put ok =>
      obtain ⟨_,_,_,events,_⟩ := ok
      rw [ih,events,List.length_cons,List.length_cons,Nat.succ_add,Nat.add_succ]

def Program.Executes (p : Program) (t : Heap) :=
  Trace p.remote p.writing (initial p.writing) p.steps t

theorem run_iff : run p = some t ↔ Program.Executes p t := steps_iff

theorem check_iff :
    check remote p = true ↔ p.remote = remote ∧ ∃ t, Program.Executes p t := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨same,live⟩
    cases ran : run p with
    | none => rw [ran] at live;cases live
    | some t => exact ⟨same,t,run_iff.mp ran⟩
  · rintro ⟨same,t,ok⟩
    rw [run_iff.mpr ok]
    exact ⟨same,rfl⟩

end JsProof.Test262.ReferencePrimitive
