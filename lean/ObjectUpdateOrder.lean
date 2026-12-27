import ObjectUpdate

/-!
Prefix and postfix share every effect, including the PutValue of the
same new value. They expose different values only on success.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Update
open Values

variable {S L R : Type} {a : Actions S L R} {d : Direction} {pos : Position}
    {h w : Heap S} {v : Value}

theorem paired (ran : Executes a ⟨d,pos⟩ h (.normal v,w)) :
    ∃ old new, adjust a.sum d old = some new ∧
      (∀ p, Executes a ⟨d,p⟩ h (.normal (Operation.returned ⟨d,p⟩ old new),w)) ∧
      Operation.returned ⟨d,pos⟩ old new = v := by
  obtain ⟨l,t,r,raw,u,old,s,new,resolved,got,conv,adj,write,eq⟩ := normal_iff.mp ran
  exact ⟨old,new,adj,fun _ => normal_iff.mpr
    ⟨l,t,r,raw,u,old,s,new,resolved,got,conv,adj,write,rfl⟩,eq⟩

theorem agrees {x y : Value} {t : Heap S}
    (pre : Executes a ⟨d,.before⟩ h (.normal x,w))
    (post : Executes a ⟨d,.after⟩ h (.normal y,t)) :
    w = t ∧ adjust a.sum d y = some x := by
  obtain ⟨old,new,adj,both,eq⟩ := paired pre
  have same := (both .after).unique post
  exact ⟨congrArg Prod.snd same,by
    have r : old = y := Completion.normal.inj (congrArg Prod.fst same)
    have l : new = x := eq
    rw [← r,← l]
    exact adj⟩

theorem bigint {i : Int} {result : Value}
    (adj : adjust a.sum d (.primitive (.big i)) = some result) :
    result = .primitive (.big (d.offset i)) := (Option.some.inj adj).symm

theorem number {x : Number} {result : Value}
    (adj : adjust a.sum d (.primitive (.number x)) = some result) :
    ∃ z, a.sum x d.one = some z ∧ result = .primitive (.number z) := by
  cases hit : a.sum x d.one with
  | none => rw [adjust,hit] at adj; cases adj
  | some z => rw [adjust,hit] at adj; cases adj; exact ⟨_,rfl,rfl⟩

theorem abrupt_same {out : Completion Value} (bad : ∀ r, out ≠ .normal r)
    (ok : Executes a ⟨d,pos⟩ h (out,w)) (other : Position) :
    Executes a ⟨d,other⟩ h (out,w) := by
  cases ok with
  | failed err => exact .failed err
  | thrown err => exact .thrown err
  | normal start next =>
    refine .normal start ?_
    cases next with
    | failed err => exact .failed err
    | thrown err => exact .thrown err
    | normal read rest =>
      refine .normal read ?_
      cases rest with
      | failed err => exact .failed err
      | thrown err => exact .thrown err
      | normal numeric committed =>
        obtain ⟨new,adj,flow⟩ := committed
        refine .normal numeric ⟨new,adj,?_⟩
        cases flow with
        | failed err => exact .failed err
        | thrown err => exact .thrown err
        | normal _ selected => exact False.elim (bad _ (congrArg Prod.fst selected).symm)

end JsProof.Objects.Update
