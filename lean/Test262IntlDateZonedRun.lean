import Test262IntlDateZonedDispatch

/-!
The view keeps the live Temporal objects. Temporary formatter and Instant allocations do not escape. The first receiver has its own locale call before the possible second construction. Each direct call then rejects for every remaining formatting continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateZoned
open Values Objects


set_option exponentiation.threshold 4096
open Intl.DateZoned (Snapshot utc request display compatible_request)
open Temporal (World validInstant)
open Temporal.LocaleFormat (Host)
abbrev Prototypes := Temporal.Family → ObjectId

def input (n : Nat) : TemporalConstruct.Input :=
  ⟨.zonedDateTime,[.big n,.text utc]⟩

def verify (p : Program) : Bool :=
  validInstant p.startNs && p.endNs.all (fun n => validInstant n)

def Valid (n : Nat) := (input n).Valid (.zonedUTC n)
theorem valid {n : Nat} (ok : validInstant n = true) : Valid n := by
  exact ⟨TemporalConstruct.exact_args (xs := (input n).args) rfl,rfl,rfl,ok⟩

def Direct (p : Program) (w : World Unit) (i : ObjectId) (proto : Prototypes) : Prop :=
  match p.endNs with
  | none => ∀ (A : Type) s id ops (k : Objects.Value → Heap Unit → Option (Outcome Unit A)),
      runOne p.parts s id ops w (.object i) k = some (.typeError,w.heap)
  | some n =>
    Valid n ∧ ∃ j t, w.create proto (.zonedUTC n) = some (j,t) ∧
      w.Created proto (.zonedUTC n) j t ∧ i ≠ j ∧
      t.internal i = some (.zonedUTC p.startNs) ∧
      Intl.DateKind.conflict t.slots (.object i) (.object j) = false ∧
      ∀ (A : Type) s id ops (k : Intl.DateKind.Next Unit A),
        runPair s id ops t (.object i) (.object j) k = some (.typeError,t.heap)

structure Passed (p : Program) : Prop where
  dispatch : ∀ s proto, Dispatched s proto
  options : ∀ q, Intl.DateZoned.Compatible q
  first : Valid p.startNs
  calls : ∀ (q : Snapshot) (env : Host) (w : World Unit) (proto : Prototypes),
    ∃ i t, w.create proto (.zonedUTC p.startNs) = some (i,t) ∧
      w.Created proto (.zonedUTC p.startNs) i t ∧
      display env q t i = some (Intl.DateZoned.value
        (Temporal.LocaleFormat.format env request (.instant p.startNs))) ∧
      Direct p t i proto

theorem verified {p} (ok : verify p = true) : Passed p := by
  obtain ⟨first,later⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨dispatched,compatible_request,valid first,?_⟩
  intro q env w proto
  obtain ⟨i,t,mk,start⟩ := w.created proto (v:=.zonedUTC p.startNs) first
  have live := start.2.2.2.1
  refine ⟨i,t,mk,start,Intl.DateZoned.visible env q live,?_⟩
  unfold Direct
  cases h : p.endNs with
  | none => exact fun _ _ _ => one_rejected live p.parts
  | some n =>
    rw [h] at later
    have bound : validInstant n = true := later
    obtain ⟨j,u,mk2,stop⟩ := t.created proto (v:=.zonedUTC n) bound
    have node := start.2.2.1
    have distinct : i ≠ j := by
      intro eq
      rw [eq,stop.2.1] at node
      cases node
    have old := ((stop.2.2.2.2.2.2.2 i _ node).2).trans live
    have right := stop.2.2.2.1
    exact ⟨valid bound,j,u,mk2,stop,distinct,old,Intl.DateZoned.together old right,
      fun _ _ _ => pair_rejected old right⟩
end JsProof.Test262.IntlDateZoned
