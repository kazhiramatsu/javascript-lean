import ObjectIteratorZipDenseMachine
import ObjectIteratorZipKeyed

/-!
Successful padding acquisition is independent of the identities
of the open source records. The keyed form fixes the corresponding
ordered keys. The same post-state and padding values are required.
This lemma applies only to successful padding, so close-on-error
effects cannot be silently dropped.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Iteration.Zip
open Values
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)

variable {S : Type}

def paddings (xs : List Lane) := xs.map Lane.padding

theorem empty_pads (rs : List Record) :
    paddings (unpadded rs) = List.replicate rs.length Value.undef := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.length_cons,List.replicate_succ]
    exact congrArg (List.cons _) ih

theorem same_padding_loop {ops : Hooks S} {it rs h xs t}
    (ok : padLoop ops it rs h = some (.normal xs,t)) (other : List Record)
    (width : other.length = rs.length) :
    ∃ ys, padLoop ops it other h = some (.normal ys,t) ∧ paddings ys = paddings xs := by
  induction rs generalizing other h xs with
  | nil =>
    cases other with
    | nil => exact ⟨_,ok,rfl⟩
    | cons => cases width
  | cons r rs ih =>
    cases other with
    | nil => cases width
    | cons q qs =>
      obtain ⟨⟨move,u⟩,ran,ok⟩ := Assign.bind_some_iff.mp ok
      cases move with
      | failed _ err => cases err <;> cases ok
      | exhausted =>
        cases ok
        refine ⟨unpadded (q::qs),Assign.bind_some_iff.mpr ⟨_,ran,rfl⟩,?_⟩
        rw [empty_pads,empty_pads,width]
      | item v =>
        obtain ⟨⟨exit,u⟩,tail,eq⟩ := Assign.bind_some_iff.mp ok
        cases exit with
        | typeError | throwValue => cases eq
        | normal rest =>
          cases eq
          obtain ⟨ys,read,same⟩ := ih tail qs (Nat.succ.inj width)
          refine ⟨fill q v :: ys,?_,congrArg (List.cons v) same⟩
          exact Assign.bind_some_iff.mpr ⟨_,ran,Assign.bind_some_iff.mpr ⟨_,read,rfl⟩⟩

theorem success_path {ops : Hooks S} {rs before xs t}
    (ok : protect ops rs before = some (.normal (xs : List Lane),t)) :
    before = (.normal xs,t) := by
  obtain ⟨completion,u⟩ := before
  cases completion with
  | normal => cases ok; rfl
  | typeError =>
    have impossible := (closeAll_iff.mp ok).prior rfl
    cases impossible
  | throwValue =>
    have impossible := (closeAll_iff.mp ok).prior rfl
    cases impossible

theorem same_padding {ops : Hooks S} {sym rs h pad xs t}
    (ok : pads ops sym rs h pad = some (.normal xs,t)) (other : List Record)
    (width : other.length = rs.length) :
    ∃ ys, pads ops sym other h pad = some (.normal ys,t) ∧ paddings ys = paddings xs := by
  cases pad with
  | none =>
    cases ok
    exact ⟨unpadded other,rfl,by rw [empty_pads,empty_pads,width]⟩
  | some p =>
    obtain ⟨⟨exit,u⟩,opened,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨out,read,protectedOk⟩ := Assign.bind_some_iff.mp ok
    have result := success_path protectedOk
    cases result
    cases exit with
    | typeError | throwValue => cases read
    | normal it =>
      obtain ⟨ys,run,eq⟩ := same_padding_loop read other width
      refine ⟨ys,?_,eq⟩
      exact Assign.bind_some_iff.mpr ⟨_,opened,Assign.bind_some_iff.mpr ⟨_,run,rfl⟩⟩

theorem same_keyed_padding {access : Access S} {pad rs h xs t}
    (ok : keyedPadding access pad rs h = some (.normal xs,t)) (other : Members)
    (names : other.map Prod.fst = rs.map Prod.fst) :
    ∃ ys, keyedPadding access pad other h = some (.normal ys,t) ∧ paddings ys = paddings xs := by
  induction rs generalizing h xs other with
  | nil =>
    cases other with
    | nil => exact ⟨_,ok,rfl⟩
    | cons => cases names
  | cons item rs ih =>
    obtain ⟨key,r⟩ := item
    cases other with
    | nil => cases names
    | cons item qs =>
      obtain ⟨k,q⟩ := item
      have eq := List.cons.inj names
      change k = key ∧ _ at eq
      cases eq.1
      obtain ⟨⟨exit,u⟩,got,ok⟩ := Assign.bind_some_iff.mp ok
      cases exit with
      | typeError | throwValue => cases ok
      | normal v =>
        obtain ⟨⟨status,s⟩,tail,ok⟩ := Assign.bind_some_iff.mp ok
        cases status with
        | typeError | throwValue => cases ok
        | normal rest =>
          cases ok
          obtain ⟨ys,read,same⟩ := ih tail qs eq.2
          refine ⟨fill q v :: ys,?_,congrArg (List.cons v) same⟩
          exact Assign.bind_some_iff.mpr ⟨_,got,Assign.bind_some_iff.mpr ⟨_,read,rfl⟩⟩

end JsProof.Objects.Iteration.Zip
