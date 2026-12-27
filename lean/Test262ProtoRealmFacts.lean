import Test262ProtoRealmReady

/-!
The ordered trace contains a separate fresh identity per construction
and a derivation of the prototype selection for every event. Intervening
statements can consume additional identities.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProtoRealm
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
theorem added_next {h : World} {x l slot t} (ok : h.add x l slot = some t) :
    t.next = h.next := by
  rw [World.add] at ok
  obtain ⟨_,_,ok⟩ := unpack ok
  cases ok
  rfl

theorem aux_next {h : World} {x l item t} (ok : h.aux x l item = some t) :
    t.next = h.next := by
  cases item <;> rw [World.aux] at ok <;>
    obtain ⟨s,_,ok⟩ := unpack ok <;> exact added_next ok

def Event.Valid (e : Event) : Prop :=
  ∀ call, Select call e.actor e.product.plan.fallback e.product.parent

inductive Sequence : Nat → List Event → Nat → Prop where
  | empty : i ≤ j → Sequence i [] j
  | emit {e : Event} : i ≤ e.product.identity → e.Valid →
    Sequence (e.product.identity + 1) rest n → Sequence i (e::rest) n

theorem Sequence.weaken {i j es n} (start : i ≤ j) (seq : Sequence j es n) :
    Sequence i es n := by
  cases seq with
  | empty le => exact .empty (Nat.le_trans start le)
  | emit le valid rest => exact .emit (Nat.le_trans start le) valid rest

theorem Sequence.append {i es j tail n} (first : Sequence i es j)
    (rest : Sequence j tail n) : Sequence i (es ++ tail) n := by
  induction first with
  | empty le => exact rest.weaken le
  | emit le valid _ ih => exact .emit le valid (ih rest)

theorem Sequence.event {i es j} (run : Sequence i es j) {e} (member : e ∈ es) :
    e.Valid ∧ i ≤ e.product.identity := by
  induction run with
  | empty => cases member
  | emit le valid tail ih =>
    cases member with
    | head => exact ⟨valid,le⟩
    | tail _ later =>
      obtain ⟨checked,after⟩ := ih later
      exact ⟨checked,Nat.le_trans le (Nat.le_of_lt after)⟩

theorem Sequence.distinct {i e es j} (run : Sequence i (e::es) j)
    {later} (member : later ∈ es) : e.product.identity < later.product.identity := by
  cases run with
  | emit _ _ tail => exact (tail.event member).2

theorem Step.sequence {s c es t} (ok : Step s c (es,t)) : Sequence s.next es t.next := by
  cases ok with
  | realm hit =>
    rw [World.start] at hit
    obtain ⟨_,_,hit⟩ := unpack hit
    obtain ⟨u,added,hit⟩ := unpack hit
    cases hit
    exact .empty (Nat.le_of_eq (added_next added).symm)
  | actor hit =>
    rw [World.install] at hit
    obtain ⟨_,_,hit⟩ := unpack hit
    obtain ⟨_,_,hit⟩ := unpack hit
    obtain ⟨_,_,hit⟩ := unpack hit
    cases hit
    exact .empty (Nat.le_succ _)
  | aux hit => exact .empty (Nat.le_of_eq (aux_next hit).symm)
  | assign => exact .empty (Nat.le_succ _)
  | compare _ _ made saved _ _ =>
    cases made with
    | result issued =>
      exact .emit (Nat.le_refl _) issued (.empty (Nat.le_of_eq (bound saved).2.1.symm))

theorem Ran.sequence {s cs es t} (ok : Ran s cs (es,t)) : Sequence s.next es t.next := by
  suffices ∀ {out}, Ran s cs out → Sequence s.next out.1 out.2.next from this ok
  clear ok
  intro out run
  induction run with
  | done => exact .empty (Nat.le_refl _)
  | more head _ ih => exact head.sequence.append ih

theorem success_sequence {p : Program} (ok : p.Success) :
    ∃ es t, p.run = some (es,t) ∧ Sequence 1 es t.next ∧
      es.length = (p.commands.filter Command.compares).length := by
  obtain ⟨_,_,es,t,run,count⟩ := ok
  exact ⟨es,t,execute_iff.mpr run,run.sequence,count⟩
end JsProof.Test262.ProtoRealm
