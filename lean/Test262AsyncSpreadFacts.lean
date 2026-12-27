import Test262AsyncSpreadMachine

/-!
Every transition preserves one generator entry and the order of all requests. A handler may add a further request only at the tail. The next completed result always occupies the first pending slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncSpread
open AsyncEdge (bind_some)
open Async (Outcome)

structure Consistent (scene : Scene) (d : Data) : Prop where
  count : d.calls = 1
  balance : d.replied.map Reply.id ++ d.pending.map Request.id = d.issued.map Request.id
  initial : ∃ extra, d.issued = scene.initial ++ extra

variable {p : Program} {x y : Data} {ops : List Op} {id fresh : Nat} {r : Outcome}
  {scene : Scene} {job : Job}

theorem initial (h : launch p = some (x,ops)) :
    Consistent p.scene x ∧ x.path = [] := by
  unfold launch at h
  obtain ⟨_,_,h⟩ := bind_some h
  obtain ⟨_,_,h⟩ := bind_some h
  obtain ⟨⟨d,_⟩,start,h⟩ := bind_some h
  obtain ⟨_,_,h⟩ := bind_some h
  cases h
  unfold enter at start
  obtain ⟨_,_,start⟩ := bind_some start
  cases start
  exact ⟨⟨rfl,rfl,[],(List.append_nil _).symm⟩,rfl⟩

theorem continued {resolve : Op} (h : continueQueued fresh x resolve = some (y,ops))
    (inv : Consistent scene x) : Consistent scene y := by
  unfold continueQueued at h
  cases eq : x.pending with
  | nil => rw [eq] at h; cases h; exact inv
  | cons _ _ =>
    rw [eq] at h
    obtain ⟨_,_,h⟩ := bind_some h
    cases h
    have balance := inv.balance
    rw [eq] at balance
    exact ⟨inv.count,balance,inv.initial⟩

theorem completed (h : complete fresh x id r = some (y,ops))
    (inv : Consistent scene x) : Consistent scene y := by
  unfold complete at h
  cases eq : x.pending with
  | nil => rw [eq] at h; cases h
  | cons req rest =>
    rw [eq] at h
    obtain ⟨_,_,h⟩ := bind_some h
    apply continued h
    refine ⟨inv.count,?_,inv.initial⟩
    have bal := inv.balance
    rw [eq,List.map_cons] at bal
    change (x.replied ++ [Reply.mk req.id x.pause.value false]).map Reply.id ++
      rest.map Request.id = x.issued.map Request.id
    rw [List.map_append,List.append_assoc]
    exact bal

theorem handed (h : handoff fresh x id r = some (y,ops))
    (inv : Consistent scene x) : Consistent scene y := by
  unfold handoff at h
  obtain ⟨previous,_,h⟩ := bind_some h
  obtain ⟨_,pending,h⟩ := bind_some h
  obtain ⟨_,_,h⟩ := bind_some h
  cases h
  have empty : x.pending = [] := by
    have ok : x.pending.isEmpty = true := AsyncEdge.guard_true pending
    cases q : x.pending with
    | nil => rfl
    | cons _ _ => rw [q] at ok; cases ok
  obtain ⟨suffix,eq⟩ := inv.initial
  refine ⟨inv.count,?_,suffix ++ [⟨fresh,previous.value⟩],?_⟩
  · have bal := inv.balance
    rw [empty,List.map_nil,List.append_nil] at bal
    change x.replied.map Reply.id ++ [fresh] =
        (x.issued ++ [Request.mk fresh previous.value]).map Request.id
    rw [List.map_append,bal]
    rfl
  · change x.issued ++ _ = _
    rw [eq,List.append_assoc]

theorem dispatch_consistent (h : dispatch p fresh x job = some (y,ops))
    (inv : Consistent p.scene x) : Consistent p.scene y := by
  rcases job with ⟨kind,result⟩
  cases kind with
  | warm _ => exact completed h inv
  | handoff _ => exact handed h inv
  | check dest =>
    change checkReply p x dest result = _ at h
    unfold checkReply at h
    obtain ⟨_,_,h⟩ := bind_some h
    obtain ⟨_,_,h⟩ := bind_some h
    cases h
    exact ⟨inv.count,inv.balance,inv.initial⟩
  | recover _ | done _ =>
    cases result <;> cases h <;> exact ⟨inv.count,inv.balance,inv.initial⟩

theorem recorded (h : record p fresh x job = some (y,ops)) (inv : Consistent p.scene x) :
    Consistent p.scene y ∧ y.path = x.path ++ [job.1] := by
  unfold record at h
  obtain ⟨⟨_,_⟩,action,h⟩ := bind_some h
  cases h
  have ok := dispatch_consistent action inv
  exact ⟨⟨ok.count,ok.balance,ok.initial⟩,rfl⟩

end JsProof.Test262.AsyncSpread
