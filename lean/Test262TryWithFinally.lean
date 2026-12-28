import Test262TryWithFlow

/-!
A nested try throws a property inside with. Its normal finally writes another property before the original throw reaches an outer empty handler. Both receiver-preserving member assignment and resolution through the object environment are represented.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryWith
open ThrowAlias (World str field invoke)
open JsProof.Values (Text)
open GeneratorMeta (unpack repack)

def setMember (v : Text) (s : World) : Option World := do
  let (.normal true,t) ← Objects.set invoke s 1 (field "p1") (str v) (.object 1) 2 | none
  pure t

theorem member_iff {v s t} : setMember v s = some t ↔
    Objects.Set invoke s 1 (field "p1") (str v) (.object 1) 2 (.normal true,t) := by
  rw [Objects.set_iff]
  constructor
  · intro h
    obtain ⟨⟨e,u⟩,hit,h⟩ := unpack h
    cases e with
    | normal b =>
      cases b with
      | true => cases h;exact hit
      | false => cases h
    | _ => cases h
  · intro hit;exact repack hit rfl

def throwP3 : Action := fun s => do
  let (v,t) ← retrieve "p3" s
  pure (.thrown v,t)

def inner (cleanup : Text) : Action :=
  TryFlow.run .undef throwP3 none (some (put "p1" cleanup))

theorem propagated {c s v t} : inner c s = some (.thrown v,t) ↔
    ∃ u, retrieve "p3" s = some (v,u) ∧ store "p1" (str c) u = some t := by
  unfold inner
  rw [TryFlow.run_iff]
  constructor
  · rintro ⟨_,_,body,first,last⟩
    obtain ⟨⟨w,u⟩,found,body⟩ := unpack body
    cases body
    cases first
    have hit := TryFlow.cleaned_iff.mpr last
    rw [TryFlow.clean] at hit
    obtain ⟨_,ran,hit⟩ := unpack hit
    obtain ⟨z,wrote,ran⟩ := unpack ran
    cases ran
    cases hit
    exact ⟨_,found,wrote⟩
  · rintro ⟨u,found,wrote⟩
    have body : throwP3 s = some (.thrown v,u) := repack found rfl
    have cleanup : put "p1" c u = some (.normal (some (str c)),t) := repack wrote rfl
    exact TryFlow.normal_keeps (u := .undef) body .absent cleanup

def outer (pre cleanup : Text) (s : World) : Option World := do
  let u ← setMember pre s
  let (.normal _,t) ← TryFlow.run .undef (inner cleanup) (some (fun _ => TryFlow.empty)) none u
    | none
  pure t

def Relayed (pre cleanup : Text) (s t : World) :=
  ∃ a v b, Objects.Set invoke s 1 (field "p1") (str pre) (.object 1) 2 (.normal true,a) ∧
    retrieve "p3" a = some (v,b) ∧ store "p1" (str cleanup) b = some t

theorem carries {c s out} (ran : inner c s = some out) :
    ∃ v, out.1 = .thrown v := by
  unfold inner TryFlow.run at ran
  obtain ⟨_,body,ran⟩ := unpack ran
  obtain ⟨⟨v,b⟩,_,body⟩ := unpack body
  cases body
  obtain ⟨_,after,ran⟩ := unpack ran
  cases after
  rw [TryFlow.clean] at ran
  obtain ⟨_,stored,ran⟩ := unpack ran
  obtain ⟨_,_,stored⟩ := unpack stored
  cases stored;cases ran
  exact ⟨v,rfl⟩

theorem outer_iff {pre c s t} : outer pre c s = some t ↔ Relayed pre c s t := by
  constructor
  · intro hit
    obtain ⟨a,wrote,hit⟩ := unpack hit
    obtain ⟨⟨status,w⟩,flow,hit⟩ := unpack hit
    obtain ⟨⟨r,b⟩,_,ran,_⟩ := TryFlow.run_iff.mp flow
    obtain ⟨v,same⟩ := carries ran
    change r = _ at same
    cases same
    obtain ⟨_,discarded,restored⟩ := (TryFlow.caught_iff ran).mp (TryFlow.run_iff.mp flow)
    cases discarded
    cases restored
    cases hit
    obtain ⟨_,found,done⟩ := propagated.mp ran
    exact ⟨_,_,_,member_iff.mp wrote,found,done⟩
  · rintro ⟨a,v,b,wrote,found,done⟩
    have ran := (propagated (c := c)).mpr ⟨_,found,done⟩
    have flow := TryFlow.caught (u := .undef) (k := fun _ => TryFlow.empty)
      (e := .normal none) (w := t) ran rfl
    exact repack (member_iff.mpr wrote) (repack (TryFlow.run_iff.mpr flow) rfl)

end JsProof.Test262.TryWith
