import Test262WithScopeTailSchedule
import Test262WithScopeTailWrites

/-!
Each remaining key produces an effect list independently of its order.
We prove existence of a complete reduction for every permitted order
and extensional agreement of the resulting global reads.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScopeTail
open Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open WithScope (Atom Stmt Program Cell Cells World Loop Machine Stack
  step strictEqual Condition Event Place Sink Right)
variable {ctx : Context} {keys order : List String} {ws more : Writes}

theorem visit {x}
    (ok : ctx.compile keys = some ws) (key : x ∈ keys) :
    ∃ part, ctx.emit x ctx.body = some part := by
  induction keys generalizing ws with
  | nil => cases key
  | cons k ks ih =>
    rw [Context.compile] at ok
    obtain ⟨a,head,ok⟩ := unpack ok
    obtain ⟨tail,done,_⟩ := unpack ok
    cases key with
    | head => exact ⟨a,head⟩
    | tail _ member => exact ih done member

theorem transferable
    (ok : ctx.compile keys = some ws)
    (subset : ∀ x, x ∈ order → x ∈ keys) :
    ∃ out, ctx.compile order = some out := by
  induction order with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨a,head⟩ := visit ok (subset x (.head _))
    obtain ⟨b,tail⟩ := ih fun y hy => subset y (.tail _ hy)
    exact ⟨b ++ a,repack head (repack tail rfl)⟩

theorem generated {w : Write} (ok : ctx.compile keys = some ws) :
    w ∈ ws ↔ ∃ x part, x ∈ keys ∧ ctx.emit x ctx.body = some part ∧ w ∈ part := by
  induction keys generalizing ws with
  | nil =>
    cases ok
    constructor
    · intro h; cases h
    · rintro ⟨_,_,mem,_⟩; cases mem
  | cons k ks ih =>
    rw [Context.compile] at ok
    obtain ⟨a,head,ok⟩ := unpack ok
    obtain ⟨b,tail,ok⟩ := unpack ok
    cases ok
    rw [List.mem_append]
    constructor
    · intro h
      cases h with
      | inl member =>
        obtain ⟨x,part,inTail,row,hit⟩ := (ih tail).mp member
        exact ⟨x,part,.tail _ inTail,row,hit⟩
      | inr member => exact ⟨k,a,.head _,head,member⟩
    · rintro ⟨x,part,member,row,hit⟩
      cases member with
      | head =>
        cases Option.some.inj (row.symm.trans head)
        exact Or.inr hit
      | tail _ inTail => exact Or.inl ((ih tail).mpr ⟨_,_,inTail,row,hit⟩)

theorem provides {w : Write} (one : ctx.compile keys = some ws)
    (two : ctx.compile order = some more) (schedule : Schedule keys order) :
    w ∈ more ↔ w ∈ ws := by
  rw [generated one,generated two]
  constructor
  · rintro ⟨x,a,member,ok,hit⟩
    exact ⟨x,a,(schedule.occurs _).mp member,ok,hit⟩
  · rintro ⟨x,a,member,ok,hit⟩
    exact ⟨x,a,(schedule.occurs _).mpr member,ok,hit⟩

theorem latest_member {x v} (read : latest ws x = some v) :
    Write.mk x v ∈ ws := by
  induction ws with
  | nil => cases read
  | cons w items ih =>
    rw [latest] at read
    cases w with
    | mk y z =>
      change (if y == x then some z else _) = _ at read
      cases equal : y == x <;> rw [equal] at read
      · exact .tail _ (ih read)
      · have h : y = x := of_decide_eq_true equal
        cases h; cases read; exact .head _

theorem no_read {x v} (absent : latest ws x = none) :
    Write.mk x v ∉ ws := by
  induction ws with
  | nil => intro h; cases h
  | cons w items ih =>
    rw [latest] at absent
    intro present
    cases h : w.name == x <;> rw [h] at absent
    · cases present with
      | head =>
        change decide (x = x) = false at h
        rw [decide_eq_true rfl] at h; cases h
      | tail _ member => exact ih absent member
    · cases absent

theorem order_independent (one : ctx.compile keys = some ws)
    (two : ctx.compile order = some more) (schedule : Schedule keys order)
    (agree : coherent ws = true) (x : String) :
    latest ws x = latest more x := by
  cases h : latest more x with
  | none =>
    cases read : latest ws x with
    | none => rfl
    | some v =>
      exact False.elim (no_read h ((provides one two schedule).mpr (latest_member read)))
  | some v =>
    have entry := (provides one two schedule).mp (latest_member h)
    exact of_decide_eq_true (for_all (xs := ws) (x := ⟨x,v⟩)
      (test := fun w => decide (latest ws w.name = some w.value)) agree entry)
end JsProof.Test262.WithScopeTail
