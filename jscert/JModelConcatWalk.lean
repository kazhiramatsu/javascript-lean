import JModelArraySource
import Test262ArrayConcatProxy
import Test262ArrayConcatProto

/-!
Proxy construction can extend the revocation registry, so each task
hands it on as well as the heap. Prototype edits have a fixed receiver
kind and must restore its prototype node after the last statement.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.ConcatWalk
open Test262 ArraySegment
open IteratorCells (Memory)
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

namespace Proxies
open Test262.ArrayConcatProxy

def walk : ArrayConcatProxy.Program → Registry → Part Memory
  | [],_ => skip
  | x :: xs,a => deliver (fun h => step a h x)
      (fun h b t => Effect a h b t x) (fun ok => effect ok) (walk xs)

theorem steps {xs a h z} : (walk xs a).seen h z ↔ Steps a h xs z := by
  induction xs generalizing a h with
  | nil =>
    constructor
    · rintro rfl; exact .stop
    · intro ok; cases ok; exact rfl
  | cons x xs ih =>
    constructor
    · rintro ⟨b,t,left,right⟩; exact .more left (ih.mp right)
    · intro ok
      cases ok with
      | more left right => exact ⟨_,_,left,ih.mpr right⟩

theorem execution {xs a h} : (walk xs a).run h = ArrayConcatProxy.run a h xs := by
  induction xs generalizing a h with
  | nil => rfl
  | cons x xs ih =>
    change (step a h x >>= fun p => (walk xs p.1).run p.2) = _
    rw [ArrayConcatProxy.run]
    cases step a h x with
    | none => rfl
    | some p => exact ih

theorem trace {xs a h z} :
    Trace (walk xs a) h z ↔ ArrayConcatProxy.run a h xs = some z := by
  rw [trace_iff,execution]

theorem at_assertion {xs a h z c expected} (tr : Trace (walk xs a) h z)
    (member : Action.check c expected ∈ xs) :
    ∃ b u t, Observation b u c expected t :=
  each (steps.mp tr.retains) member

theorem replay (p : ArrayConcatProxy.Program) (ok : verify p = true) :
    Replay (some initial) (walk p {}) := by
  have yes : (ArrayConcatProxy.run {} initial p).isSome = true := (Bool.and_eq_true_iff.mp ok).2
  cases hit : ArrayConcatProxy.run {} initial p with
  | none => rw [hit] at yes; cases yes
  | some t =>
    have tr := trace.mpr hit
    exact ⟨_,_,rfl,tr,tr.retains⟩

theorem file :
    Pass mode src ↔ Accepted sys s lexAll parse mode src (fun xs =>
      (∃ c expected, Action.check c expected ∈ xs) ∧ ∃ z, (walk xs {}).seen initial z) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => steps.symm

end Proxies

namespace Prototype
open Test262.ArrayConcatProto

def command (k : ArrayConcatProto.Kind) (x : ArrayConcatProto.Step) :=
  update (fun h => step k h x) (fun h t => Effect k h t x) (fun ok => effect ok)

theorem steps {k xs h z} :
    (series (command k) xs).seen h z ↔ Steps k h xs z := by
  induction xs generalizing h with
  | nil =>
    constructor
    · rintro rfl; exact .stop
    · intro ok; cases ok; exact rfl
  | cons x xs ih =>
    constructor
    · rintro ⟨t,left,right⟩; exact .more left (ih.mp right)
    · intro ok
      cases ok with
      | more left right => exact ⟨_,left,ih.mpr right⟩

theorem execution {k xs h} : (series (command k) xs).run h = exec k h xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    change (step k h x >>= (series (command k) xs).run) = _
    rw [exec]
    cases step k h x with
    | none => rfl
    | some _ => exact ih

def program (p : ArrayConcatProto.Program) : Part Memory :=
  gate (fun _ => p.first.valid && hasTest p.body)
    (fun _ => p.first.valid = true ∧ ∃ c, Step.test c ∈ p.body)
    (fun ok => let ⟨v,t⟩ := Bool.and_eq_true_iff.mp ok; ⟨v,witness t⟩) <|
  thenNext (series (command p.first.kind) p.body) <|
  gate (fun h => decide (h.node p.first.kind.proto = some (parent p.first.kind)))
    (fun h => h.node p.first.kind.proto = (initial p.first).node p.first.kind.proto)
    (fun ok => (of_decide_eq_true ok).trans (installed p.first).2.2.symm) skip

theorem observations {p : ArrayConcatProto.Program} {z} :
    (program p).seen (initial p.first) z ↔ p.Completed z := by
  constructor
  · rintro ⟨⟨valid,test⟩,_,body,restored,rfl⟩
    exact ⟨valid,test,steps.mp body,restored⟩
  · rintro ⟨valid,test,body,restored⟩
    exact ⟨⟨valid,test⟩,_,steps.mpr body,restored,rfl⟩

theorem trace {p : ArrayConcatProto.Program} {z} :
    Trace (program p) (initial p.first) z ↔ p.run = some z := by
  rw [trace_iff,ArrayConcatProto.Program.run]
  change ((guard (p.first.valid && hasTest p.body) : Option Unit) >>= fun _ =>
    (series (command p.first.kind) p.body).run (initial p.first) >>= fun u =>
    (guard (decide (u.node p.first.kind.proto = some (parent p.first.kind))) : Option Unit)
      >>= fun _ => some u) = some z ↔ _
  rw [execution] <;> rfl

theorem replay (p : ArrayConcatProto.Program) (ok : verify p = true) :
    Replay (some (initial p.first)) (program p) := by
  unfold verify at ok
  cases hit : p.run with
  | none => rw [hit] at ok; cases ok
  | some t =>
    have tr := trace.mpr hit
    exact ⟨_,_,rfl,tr,tr.retains⟩

theorem file :
    Pass mode src ↔ Accepted sys s lexAll parse mode src
      (fun p => ∃ z, (program p).seen (initial p.first) z) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => exists_congr fun _ => observations.symm

end Prototype
end JsProof.JSCert.Registered.ConcatWalk
