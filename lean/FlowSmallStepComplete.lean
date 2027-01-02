import FlowSmallStep

/-!
Every call probes exactly one configuration. The least sufficient
budget counts the initial configuration as well as all subsequent
transitions. The source machine need not have any global bound.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.SmallStep

open Conditions
variable {S : Type} {model : SmallStep S} {s t u v : S} {i j n : Nat}

theorem witness {post : Post S Unit}
    (ok : check model.machine n (start S) post s) :
    ∃ t k, model.Path s t k ∧ model.final t = true ∧ post () t := by
  induction n generalizing s with
  | zero => exact False.elim ok
  | succ n ih =>
    have cont : check model.machine n (model.next s) post s := ok.2
    cases final : model.final s with
    | true =>
      rw [stop final] at cont
      exact ⟨s,0,.here,final,cont⟩
    | false =>
      cases advancing : model.advance s with
      | none =>
        rw [blocked final advancing] at cont
        exact False.elim cont
      | some u =>
        have edge : model.Edge s u := ⟨final,advancing⟩
        rw [edge.step] at cont
        obtain ⟨t,k,path,accepted,h⟩ := ih (s := u) cont
        exact ⟨t,k+1,.next edge path,accepted,h⟩

theorem check_iff {post : Post S Unit} :
    check model.machine n (start S) post s ↔
    ∃ t k, model.Path s t k ∧ model.final t = true ∧ k+1 ≤ n ∧ post () t := by
  constructor
  · intro ok
    obtain ⟨t,k,path,final,ans⟩ := witness ok
    exact ⟨t,k,path,final,((path.depth final n post).mp ok).1,ans⟩
  · rintro ⟨t,k,path,final,le,ans⟩
    exact (path.depth final n post).mpr ⟨le,ans⟩

theorem runs_iff :
    Runs model.machine (start S) s () t ↔ (∃ n, model.Path s t n) ∧ model.final t = true := by
  constructor
  · intro ran
    obtain ⟨n,enough⟩ := complete ran
    obtain ⟨_,k,path,final,rfl⟩ := witness (enough n (Nat.le_refl _) (fun _ w => w = t) rfl)
    exact ⟨⟨k,path⟩,final⟩
  · rintro ⟨⟨_,path⟩,final⟩
    exact (path.depth final).runs

theorem depth_iff :
    Depth model.machine (start S) s () t (n+1) ↔ model.Path s t n ∧ model.final t = true := by
  constructor
  · intro cost
    obtain ⟨⟨k,path⟩,final⟩ := runs_iff.mp cost.runs
    cases Nat.succ.inj ((path.depth final).unique cost).1
    exact ⟨path,final⟩
  · exact fun ⟨path,final⟩ => path.depth final

theorem continue_iff {A : Type} {k : Unit → Plan S Unit Unit A} {a : A} :
    Runs model.machine ((start S).bind k) s a u ↔ ∃ t n, model.Path s t n ∧
      model.final t = true ∧ Runs model.machine (k ()) t a u := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,t,first,last⟩
    obtain ⟨⟨n,path⟩,final⟩ := runs_iff.mp first
    exact ⟨t,n,path,final,last⟩
  · rintro ⟨t,n,path,final,last⟩
    exact ⟨(),t,(path.depth final).runs,last⟩

end JsProof.Flow.SmallStep
