import Test262PromiseSurfaceProbeLaw

/-!
The getter has no setter. A trial write reads the value twice with the same receiver through the same descriptor. Each stage carries its own evidence of the tested writes and deletion, so the next stage receives the mutated heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseSurface
open Objects (ObjectId Key Get Set Object)
open GeneratorMeta (Store str)
open Async (bind_some)

def trial := str "unlikelyValue"

theorem thenSome {α β : Type} {x : Option α} {a : α} {f : α → Option β} {b : β}
    (known : x = some a) (ok : f a = some b) : (x >>= f) = some b := by
  rw [known]
  exact ok

theorem reject_species_write {h : Store} {o : Object} (hit : h.node ctor = some o)
    (slot : o.own speciesKey = some speciesDescriptor) :
    Get access h ctor speciesKey (.object ctor) 1 (.normal (.object ctor),h) ∧
    Set access h ctor speciesKey trial (.object ctor) 1 (.normal false,h) ∧
    Properties.same (.object ctor) trial = false ∧ forbidden h = some h := by
  have first : Get access h ctor speciesKey (.object ctor) 1 (.normal (.object ctor),h) :=
    ⟨_,.own hit slot,.getter⟩
  have write : Set access h ctor speciesKey trial (.object ctor) 1 (.normal false,h) :=
    ⟨_,.own hit slot,.missing⟩
  refine ⟨first,write,rfl,?_⟩
  have compare : GeneratorMeta.trialValue (.object ctor) = some trial := rfl
  unfold forbidden
  apply thenSome (Objects.get_iff.mp first)
  apply thenSome compare
  apply thenSome (Objects.set_iff.mp write)
  exact thenSome (Objects.get_iff.mp first) rfl

structure AccessorEffect (h t : Store) (write : Bool) : Prop where
  own : ∃ o, h.node ctor = some o ∧ o.own speciesKey = some speciesDescriptor
  noWrite : write = true →
    Get access h ctor speciesKey (.object ctor) 1 (.normal (.object ctor),h) ∧
    Set access h ctor speciesKey trial (.object ctor) 1 (.normal false,h) ∧
    Properties.same (.object ctor) trial = false ∧ forbidden h = some h
  deleted : Properties.delete h ctor speciesKey = some (.normal true,t)
  removed : Removed h t ctor speciesKey

theorem species_effect {h t : Store} {write : Bool} (ok : species h write = some t) :
    AccessorEffect h t write := by
  unfold species at ok
  obtain ⟨o,hit,ok⟩ := bind_some ok
  obtain ⟨d,slot,ok⟩ := bind_some ok
  obtain ⟨_,guarded,afterGuard⟩ := bind_some ok
  have same : d = speciesDescriptor := of_decide_eq_true (GeneratorMeta.guarded guarded)
  subst d
  have test := reject_species_write hit slot
  have del : GeneratorMeta.deleteCheck h ctor speciesKey true = some t := by
    cases write with
    | true =>
      change (forbidden h >>= fun r => GeneratorMeta.deleteCheck r ctor speciesKey true) = _ at afterGuard
      rw [test.2.2.2] at afterGuard
      exact afterGuard
    | false => exact afterGuard
  obtain ⟨deleted,after⟩ := removed hit slot rfl del
  exact ⟨⟨_,hit,slot⟩,fun _ => test,deleted,after⟩

inductive Effect (s : Start) (h t : Store) : Probe → Prop where
  | data {base name spec i} :
    Owner.id s base = some i → Verified h t i name spec → Effect s h t (.data base name spec)
  | accessor {write} : AccessorEffect h t write → Effect s h t (.accessor write)

theorem observed {s : Start} {h t : Store} {q : Probe} (ok : q.run s h = some t) :
    Effect s h t q := by
  cases q with
  | data =>
    rw [Probe.run] at ok
    obtain ⟨i,owner,probe⟩ := bind_some ok
    exact .data owner (data_effect probe)
  | accessor => exact .accessor (species_effect ok)

def run (s : Start) : Store → List Probe → Option Store
  | h,[] => some h
  | h,q :: qs => do run s (← q.run s h) qs

inductive Steps (s : Start) : Store → List Probe → Store → Prop where
  | done (h) : Steps s h [] h
  | more {h t : Store} {q : Probe} {qs u} : q.run s h = some t → Effect s h t q → Steps s t qs u →
    Steps s h (q :: qs) u

theorem Steps.complete {s : Start} {h qs t} (history : Steps s h qs t) :
    run s h qs = some t := by
  induction history with
  | done => rfl
  | more step _ _ ih => rw [run,step]; exact ih

theorem steps_iff {s : Start} {h qs t} : run s h qs = some t ↔ Steps s h qs t := by
  refine ⟨?_,Steps.complete⟩
  induction qs generalizing h with
  | nil => intro ok; cases ok; exact .done _
  | cons q qs ih =>
    intro ok
    rw [run] at ok
    obtain ⟨u,step,more⟩ := bind_some ok
    exact .more step (observed step) (ih more)

end JsProof.Test262.PromiseSurface
