import Test262SyncEvalParamsProbe

set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.SyncEvalParams
theorem Arrow.finished (a : Arrow) (b : Block) (g : Global) (rhs : Option Text)
    (pos : a.position = .absent)
    (read : AsyncEvalParams.Inner.parse a.text = some ⟨.arguments,rhs⟩) :
    a.finish b g =
      (b.count (Cell.initialize rhs) a.captures).map (fun r => (r,g)) := by
  unfold finish
  rw [read]
  have ok : (guard (a.position = .absent) : Option Unit) = some () := by
    rw [pos]; rfl
  rw [ok]
  change ((Target.arrow a).call ⟨.arguments,rhs⟩ g >>= _) = _
  rw [arrow_started a rhs g pos]
  let s := scope g (Cell.initialize rhs) a.captures
  change (b.run s >>= fun r => some (r,(s.enter b.binding).global)) = _
  rw [show (s.enter b.binding).global = g from (enter_preserves s b.binding).1]
  unfold s
  rw [Block.ran]
  cases b.count (Cell.initialize rhs) a.captures <;> rfl

theorem approved_iff (a : Arrow) (g : Global) (out : Option Receipt) :
    (out.map (fun r => (r,g))).any (fun (r,h) =>
      decide (r.stop = .complete) && (Target.arrow a).after g h) = true ↔ Accepted out := by
  cases out with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,bad,_⟩; cases bad
  | some r =>
    change (decide (r.stop = .complete) && (Target.arrow a).after g g) = true ↔ _
    rw [final_probe _ _ rfl,Bool.and_true,decide_eq_true_eq,accepted_iff]
    rfl

theorem Arrow.observed (a : Arrow) (b : Block) (g : Global) (rhs : Option Text)
    (pos : a.position = .absent)
    (read : AsyncEvalParams.Inner.parse a.text = some ⟨.arguments,rhs⟩) :
    a.observe b g = true ↔ b.Expected (b.binding.shadows (Cell.initialize rhs))
      (if a.captures then some (Cell.initialize rhs) else none) := by
  rw [observe,a.finished b g rhs pos read,approved_iff,b.count_iff]

theorem Arrow.observe_iff (a : Arrow) (b : Block) (g : Global) :
    a.observe b g = true ↔ a.Expected b := by
  unfold Expected
  constructor
  · intro ok
    have hit : ∃ out, a.finish b g = some out := by
      cases r : a.finish b g with
      | none => rw [observe,r] at ok; cases ok
      | some x => exact ⟨x,rfl⟩
    obtain ⟨out,hit⟩ := hit
    unfold finish at hit
    obtain ⟨_,pre,hit⟩ := AsyncEdge.bind_some hit
    obtain ⟨d,read,hit⟩ := AsyncEdge.bind_some hit
    obtain ⟨_,valid,_⟩ := AsyncEdge.bind_some hit
    have pos : a.position = .absent := AsyncEdge.guard_true pre
    obtain ⟨name,rhs⟩ := d
    have id : name = .arguments := AsyncEdge.guard_true valid
    cases id
    exact ⟨pos,rhs,read,(a.observed b g rhs pos read).mp ok⟩
  · rintro ⟨pos,rhs,read,ok⟩
    exact (a.observed b g rhs pos read).mpr ok

end JsProof.Test262.SyncEvalParams
