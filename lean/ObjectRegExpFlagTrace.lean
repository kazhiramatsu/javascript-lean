import ObjectRegExpFlagsAccess
import ObjectAssignPlan

/-! Recover the actual read behind any character in the flags
getter's result. The getters may have effects. The witness carries
the intermediate heap at which the corresponding property was read.
No condition on the internal matcher flags is necessary. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpFlags
open Values (Text)
variable {S : Type} {call : Calls S} {h t : Heap S} {codes : Text} {f q : Flag}

theorem unit_inj (same : q.unit = f.unit) : q = f := by
  cases q <;> cases f <;> first | rfl | cases same

theorem head_step (ok : Steps call i fuel (f :: fs) h (.normal codes,t)) :
    ∃ v u tail, Get call h i f.key (.object i) fuel (.normal v,u) ∧
      Steps call i fuel fs u (.normal tail,t) ∧ codes = prepend f (Properties.truthy v) tail := by
  have eq := collect_iff.mpr ok
  rw [collect] at eq
  obtain ⟨⟨c,u⟩,first,last⟩ := Assign.bind_some_iff.mp eq
  cases c with
  | typeError | throwValue => cases last
  | normal v =>
    change (collect call i fuel fs u).map _ = _ at last
    obtain ⟨⟨a,w⟩,hit,done⟩ := Assign.map_some last
    cases a with
    | typeError | throwValue => cases done
    | normal tail =>
      cases done
      exact ⟨v,u,tail,get_iff.mpr first,collect_iff.mp hit,rfl⟩

theorem skip (different : q ≠ f) (b : Bool) (tail : Text) :
    (prepend f b tail).contains q.unit = tail.contains q.unit := by
  have ne : (q.unit == f.unit) = false :=
    Bool.eq_false_iff.mpr fun hit => different (unit_inj (Nat.eq_of_beq_eq_true hit))
  unfold prepend
  split
  · rw [List.contains_cons,ne];rfl
  · rfl

theorem excluded (ok : Steps call i fuel fs h (.normal codes,t)) (absent : q ∉ fs) :
    codes.contains q.unit = false := by
  induction fs generalizing h codes with
  | nil => cases ok;rfl
  | cons f fs ih =>
    obtain ⟨v,u,tail,_,rest,rfl⟩ := head_step ok
    have ne : q ≠ f := by rintro rfl;exact absent (.head _)
    rw [skip ne]
    exact ih rest (fun member => absent (.tail _ member))

inductive Visited (call : Calls S) (i fuel : Nat) (q : Flag)
    (before after : Heap S) (value : Value) : List Flag → Heap S → Text → Heap S → Prop where
  | here : Get call before i q.key (.object i) fuel (.normal value,after) →
      Steps call i fuel rest after (.normal suffix,last) →
      Visited call i fuel q before after value (q :: rest) before
        (prepend q (Properties.truthy value) suffix) last
  | later : Get call initial i (flag : Flag).key (.object i) fuel (.normal item,nextHeap) →
      Visited call i fuel q before after value rest nextHeap suffix last →
      Visited call i fuel q before after value (flag :: rest) initial
        (prepend flag (Properties.truthy item) suffix) last

theorem actual (ok : Visited call i fuel q a b v fs h codes t) :
    Get call a i q.key (.object i) fuel (.normal v,b) ∧ Steps call i fuel fs h (.normal codes,t) := by
  induction ok with
  | here hit rest => exact ⟨hit,.next hit rest⟩
  | later first _ ih => exact ⟨ih.1,.next first ih.2⟩

theorem trace (ok : Steps call i fuel fs h (.normal codes,t)) (unique : fs.Nodup)
    (member : q ∈ fs) :
    ∃ a b v, Visited call i fuel q a b v fs h codes t ∧
      codes.contains q.unit = Properties.truthy v := by
  induction fs generalizing h codes with
  | nil => cases member
  | cons f fs ih =>
    obtain ⟨v,u,tail,head,rest,rfl⟩ := head_step ok
    obtain ⟨first,others⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with eq|later
    · subst f
      refine ⟨h,u,v,.here head rest,?_⟩
      cases value : Properties.truthy v with
      | false => exact excluded rest first
      | true =>
        have yes := Nat.beq_refl q.unit
        change (q.unit :: tail).contains q.unit = true
        rw [List.contains_cons,show (q.unit == q.unit) = true from yes];rfl
    · obtain ⟨a,b,w,hit,seen⟩ := ih rest others later
      have ne : q ≠ f := by rintro rfl;exact first later
      exact ⟨a,b,w,.later head hit,(skip ne _ _).trans seen⟩

theorem reads (ok : Steps call i fuel order h (.normal codes,t)) (q : Flag) :
    ∃ a b v, Visited call i fuel q a b v order h codes t ∧
      codes.contains q.unit = Properties.truthy v :=
  trace ok (by decide) (covers q)

end JsProof.Objects.RegExpFlags
