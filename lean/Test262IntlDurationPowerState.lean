import ObjectIntlDurationReturn
import Test262IntlDurationRejectState

/-!
The positive and sign-flipped computed properties are allocated separately. The formatter instance and its method remain in the same frame. A classification works for all possible host partition strings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationPower
open Values Objects


open Intl.Duration (Record Store Axis single extend Call singleCall opposite)
open IntlDurationReject (Stable holder)
open GeneratorMeta (key)
open IntlUnboundMethods (API)
open IntlBrand (r)
open NumberOps (Exact)
def service : API := .duration

structure Event (h : Store) (entries : Intl.Digits.Access.Entries) (d : Record) (expect : Bool) : Prop where
  read : ∀ call, Get call h 11 (key "format") (.object 11) 2 (.normal (.object r.function),h)
  brand : ∀ A (k : Intl.Entry.After Unit A),
    Intl.enter service.slots service.service.name (.object 11) [.object h.nodes.length] (extend h entries) k =
      k 11 [.object h.nodes.length] (extend h entries)
  formatted : Call h entries d expect
  after : Stable service (extend h entries)

theorem event {h : Store} (live : Stable service h) {xs d valid}
    (call : Call h xs d valid) : Event h xs d valid := by
  refine ⟨?_,fun _ k => Intl.accepts ((IntlUnboundMethods.installed service).branded IntlBrand.empty) k,
    call,live.allocate _⟩
  intro callback
  exact ⟨_,.parent live.receiver rfl rfl (.own live.parent (Object.own_put _ _ _)),.data⟩

structure Case where
  axis : Axis
  value : Number
  integer : Int
  accept : Bool

def Case.after (c : Case) (h : Store) :=
  extend (extend h (single c.axis c.value)) (single c.axis c.value.negate)

structure Right (c : Case) : Prop where
  number : Exact (.number c.value) c.integer
  bound : c.axis.below c.integer.natAbs = c.accept

structure Tested (h : Store) (c : Case) : Prop where
  positive : Event h (single c.axis c.value) (c.axis.put {} c.integer) c.accept
  negative : Event (extend h (single c.axis c.value)) (single c.axis c.value.negate)
    (c.axis.put {} (-c.integer)) c.accept

theorem tested {h : Store} (live : Stable service h) {c : Case} (ok : Right c) : Tested h c := by
  have plus := event live (singleCall live.root c.axis ok.number ok.bound)
  have minus : c.axis.below (-c.integer).natAbs = c.accept := by rw [Int.natAbs_neg,ok.bound]
  exact ⟨plus,event plus.after (singleCall plus.after.root c.axis (opposite ok.number) minus)⟩

inductive Runs : Store → List Case → Store → Prop where
  | done : Runs h [] h
  | next : Tested h c → Runs (c.after h) cs t → Runs h (c::cs) t

theorem sequence {h : Store} (live : Stable service h) {xs : List Case} (ok : ∀ c ∈ xs, Right c) :
    ∃ t, Runs h xs t ∧ Stable service t := by
  induction xs generalizing h with
  | nil => exact ⟨h,.done,live⟩
  | cons x xs ih =>
    have first := tested live (ok x (.head _))
    obtain ⟨t,rest,last⟩ := ih first.negative.after (fun _ mem => ok _ (.tail _ mem))
    exact ⟨t,.next first rest,last⟩

theorem Runs.preserves {h xs t} (run : Runs h xs t) {i o} (found : h.node i = some o) :
    t.node i = some o := by
  induction run with
  | done => exact found
  | next _ _ ih => exact ih (Heap.allocate_preserves (Heap.allocate_preserves found _) _)
end JsProof.Test262.IntlDurationPower
