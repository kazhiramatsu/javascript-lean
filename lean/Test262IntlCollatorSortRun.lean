import Test262IntlCollatorSortRead
import ObjectIntlCollatorSortCall
import ObjectIntlCollatorSortPair

/-!
The mutable array survives the complete locale/options matrix. Each round
uses its current order for both sorts. A fresh Collator per localeCompare
needs the explicit finite sign-consistency premise. A cached getter on the
same Collator has no cross-instance premise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCollatorSort
open Values Objects


open Intl.CollatorSort
open ArrayCallback.Dense (buffer)
open Intl

abbrev Memory := Heap Unit

structure Data where
  reference : Case → Order
  localize : Case → Order

def Data.active (d : Data) (locale : Bool) (c : Case) :=
  if locale then d.localize c else d.reference c

def Domain (p : Program) := p.inputs.map Compare.text

/-- Cross-instance condition over just the finite comparisons used in
the source. No ordering of distinct code points is prescribed. -/
def Contract (d : Data) (p : Program) :=
  p.locale = true → ∀ c ∈ schedule, Agrees (d.reference c) (d.localize c) (Domain p)

structure Context where
  call : Calls Unit
  proto : ObjectId
  wrapper : ObjectId
  bound : ObjectId

/-- For the first program the reference wraps the method call and
the mutation uses the detached getter. For the second program the
reference is detached and the mutation wraps localeCompare. -/
def Context.ref (ctx : Context) (locale : Bool) := if locale then ctx.bound else ctx.wrapper
def Context.actual (ctx : Context) (locale : Bool) := if locale then ctx.wrapper else ctx.bound

inductive Runs (ctx : Context) (p : Program) (d : Data) (i : Nat) :
    List Case → List Objects.Value → Memory → Memory → Prop
  | done : View h i xs → xs.Perm (Domain p) → Runs ctx p d i [] xs h h
  | step :
    CallsAs (d.reference c) (Domain p) → CallsAs (d.active p.locale c) (Domain p) →
    Pair ctx.call ctx.proto (ctx.ref p.locale) (ctx.actual p.locale) i (d.reference c)
      (d.active p.locale c) (Domain p) xs ys h u →
    Runs ctx p d i cs ys u t → Runs ctx p d i (c::cs) xs h t

theorem loopRuns {ctx : Context} {p : Program} {d : Data} {i : Nat} {xs h}
    (ok : Inputs (Domain p)) (signs : Contract d p)
    (v : View h i xs) (perm : xs.Perm (Domain p))
    {cs} (sub : ∀ c ∈ cs, c ∈ schedule) : ∃ t, Runs ctx p d i cs xs h t := by
  induction cs generalizing xs h with
  | nil => exact ⟨_,.done v perm⟩
  | cons c cs ih =>
    have agree : Agrees (d.reference c) (d.active p.locale c) (Domain p) := by
      rw [Data.active]
      cases flag : p.locale with
      | false => exact Agrees.same (d.reference c) _
      | true => exact signs flag c (sub _ (.head _))
    obtain ⟨ys,u,both,next,more⟩ := pair ctx.call ctx.proto (ctx.ref p.locale)
      (ctx.actual p.locale) v perm agree
    obtain ⟨t,run⟩ := ih next more (fun _ m => sub _ (.tail _ m))
    exact ⟨t,.step (callsAs _ ok) (callsAs _ ok) both run⟩

def verify (locale : Bool) (p : Program) : Bool :=
  decide (p.locale = locale) && decide (2 ≤ p.inputs.length) &&
    decide (p.inputs.length ≤ Arrays.maxLength) && p.inputs.all Strings.allowed

def Passed (locale : Bool) (p : Program) : Prop :=
  p.locale = locale ∧ 2 ≤ p.inputs.length ∧ Cached ∧ schedule.length = 18 ∧
  ∀ (ctx : Context) (d : Data), Contract d p → ∀ (h : Memory),
    let (i,u) := h.allocate (buffer (some ctx.proto) (Domain p))
    ∃ t, Runs ctx p d i schedule (Domain p) u t

theorem inputs {xs : List Text} (ok : xs.all Strings.allowed = true) :
    Inputs (xs.map Compare.text) := by
  induction xs with
  | nil => intro _ m; cases m
  | cons x xs ih =>
    obtain ⟨good,more⟩ := (Bool.and_eq_true _ _).mp ok
    intro a m
    cases m with
    | head => exact ⟨_,rfl,good⟩
    | tail _ t => exact ih more a t

theorem verified {locale p} (yes : verify locale p = true) : Passed locale p := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨⟨⟨profile,enough⟩,small⟩,ok⟩ := yes
  have bound : (Domain p).length ≤ Arrays.maxLength := by
    rw [Domain,List.length_map];exact small
  refine ⟨profile,enough,cached,rfl,?_⟩
  intro ctx d signs h
  exact loopRuns (inputs ok) signs
    (bufferView (Heap.node_allocate h (buffer (some ctx.proto) (Domain p))) bound)
    (List.Perm.refl _) (fun _ m => m)

end JsProof.Test262.IntlCollatorSort
