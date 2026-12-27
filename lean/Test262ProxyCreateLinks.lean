import Test262ProxyCreate

/-!
At all reachable Script boundaries, a revoker has a live reference exactly
when it is attached to a proxy whose target and handler slots are present.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Linked : List Cell → Prop
  | [] => True
  | c :: cs => c.Linked ∧ Linked cs

theorem Cell.start_linked (cap t h f) : (Cell.start cap t h f).Linked := by
  change f.isSome = (f.isSome && true)
  cases f.isSome <;> rfl

theorem Cell.Linked.after {c : Cell} (ok : c.Linked) : c.revoke.Linked := by
  unfold Cell.revoke
  cases held : c.held with
  | false => exact ok
  | true =>
    change false = (c.function.isSome && false)
    exact (Bool.and_false _).symm

theorem Linked.lookup {cs i c} (ok : Linked cs) (hit : cell cs i = some c) : c.Linked := by
  induction cs generalizing i with
  | nil => cases hit
  | cons x xs ih =>
    rw [Linked] at ok
    cases i with
    | zero => cases hit; exact ok.1
    | succ i => exact ih ok.2 hit

theorem Linked.add {cs} {c : Cell} (ok : Linked cs) (extra : c.Linked) : Linked (cs ++ [c]) := by
  induction cs with
  | nil => exact ⟨extra,True.intro⟩
  | cons x xs ih =>
    rw [Linked] at ok
    exact ⟨ok.1,ih ok.2⟩

theorem Linked.clear {cs} (ok : Linked cs) (i : Nat) : Linked (ProxyCreate.clear cs i) := by
  induction cs generalizing i with
  | nil => exact True.intro
  | cons c cs ih =>
    rw [Linked] at ok
    cases i with
    | zero => exact ⟨ok.1.after,ok.2⟩
    | succ i => exact ⟨ok.1,ih ok.2 i⟩

variable {s t : World}

theorem allocation_preserves (ok : Linked s.cells) (target handler cap form) :
    Linked (allocate s target handler cap form).2.cells := by
  cases form <;> exact ok.add (Cell.start_linked ..)

theorem creation_preserves {c v} (ok : Linked s.cells) (hit : create s c = some (.ok (v,t))) :
    Linked t.cells := by
  obtain ⟨a,b,_,_,how⟩ := create_iff.mp hit
  have success {f r} (made : Makes s f a b (.ok r)) : Linked r.2.cells := by
    cases made with
    | object => exact allocation_preserves ok _ _ _ _
  exact success how

theorem binding_preserves {x v} (ok : Linked s.cells) (hit : s.bind x v = some t) :
    Linked t.cells := by
  rw [World.bind] at hit
  obtain ⟨_,_,hit⟩ := unpack hit
  cases hit
  exact ok

theorem declaration_preserves {x value} (ok : Linked s.cells)
    (hit : declare s x value = some t) : Linked t.cells := by
  cases value with
  | data =>
    rw [declare] at hit
    obtain ⟨_,_,bind⟩ := unpack hit
    exact binding_preserves ok bind
  | create =>
    rw [declare] at hit
    obtain ⟨e,made,bind⟩ := unpack hit
    cases e with
    | error => cases bind
    | ok p =>
      obtain ⟨v,u⟩ := p
      exact binding_preserves (creation_preserves ok made) bind

theorem call_preserves {fuel v reply} (ok : Linked s.cells)
    (ran : call s fuel v = some (reply,t)) : Linked t.cells := by
  induction fuel generalizing v with
  | zero => cases ran
  | succ n ih =>
    cases v with
    | revoker i =>
      rw [call,revoke] at ran
      obtain ⟨_,_,ran⟩ := unpack ran
      obtain ⟨_,_,ran⟩ := unpack ran
      cases ran; exact ok.clear i
    | proxy i =>
      rw [call] at ran
      obtain ⟨c,_,ran⟩ := unpack ran
      cases valid : c.shape.canCall with
      | false => rw [valid] at ran; cases ran; exact ok
      | true =>
        rw [valid] at ran
        cases active : c.slots with
        | none => rw [active] at ran; cases ran; exact ok
        | some pair =>
          obtain ⟨target,handler⟩ := pair
          rw [active] at ran
          cases handler with
          | empty => exact ih ran
          | _ => cases ran
    | _ => cases ran; exact ok

theorem invoke_preserves {x b v} (ok : Linked s.cells)
    (ran : invoke s x b = some (v,t)) : Linked t.cells := by
  rw [invoke] at ran
  obtain ⟨obj,_,ran⟩ := unpack ran
  cases b with
  | false => exact call_preserves ok ran
  | true =>
    change construct s obj = _ at ran
    unfold construct at ran
    obtain ⟨cap,_,ran⟩ := unpack ran
    cases valid : cap.canConstruct with
    | false => rw [valid] at ran; cases ran; exact ok
    | true =>
      rw [valid] at ran
      cases obj with
      | proxy =>
        obtain ⟨_,_,ran⟩ := unpack ran
        obtain ⟨_,_,ran⟩ := unpack ran
        cases ran; exact ok
      | _ => cases ran

theorem read_preserves {x k v} (ok : Linked s.cells)
    (ran : read s x k = some (v,t)) : Linked t.cells := by
  rw [read] at ran
  obtain ⟨obj,_,ran⟩ := unpack ran
  cases obj with
  | proxy =>
    obtain ⟨c,_,ran⟩ := unpack ran
    cases active : c.slots with
    | none => rw [active] at ran; cases ran; exact ok
    | some pair =>
      obtain ⟨target,handler⟩ := pair
      rw [active] at ran
      cases target with
      | data =>
        cases handler with
        | append =>
          obtain ⟨_,_,ran⟩ := unpack ran
          obtain ⟨_,_,ran⟩ := unpack ran
          cases ran; exact ok
        | _ => cases ran
      | _ => cases ran
  | _ => cases ran

theorem evaluation_preserves {e v} (ok : Linked s.cells)
    (ran : evaluate s e = some (v,t)) : Linked t.cells := by
  cases e with
  | inspect | order =>
    rw [evaluate] at ran
    obtain ⟨_,_,ran⟩ := unpack ran
    cases ran; exact ok
  | invoke => exact invoke_preserves ok ran
  | read => exact read_preserves ok ran
  | create =>
    rw [evaluate] at ran
    obtain ⟨out,_,ran⟩ := unpack ran
    cases out <;> cases ran
    exact ok

theorem Step.linked {c es} (ran : Step s c (es,t)) (ok : Linked s.cells) : Linked t.cells := by
  cases ran with
  | declare hit => exact declaration_preserves ok hit
  | invoke hit => exact invoke_preserves ok hit
  | observe hit _ => exact evaluation_preserves ok hit
  | verify hit =>
    obtain ⟨_,_,_,_,same,_⟩ := verified hit
    rw [same]; exact ok

theorem Ran.linked {cs es} (ran : Ran s cs (es,t)) (ok : Linked s.cells) : Linked t.cells := by
  suffices ∀ {out}, Ran s cs out → Linked s.cells → Linked out.2.cells from this ran ok
  clear ran ok
  intro out steps
  induction steps with
  | done => exact fun h => h
  | more head _ tail => exact fun h => tail (head.linked h)
end JsProof.Test262.ProxyCreate
