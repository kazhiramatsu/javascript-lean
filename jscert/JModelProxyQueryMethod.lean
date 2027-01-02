import JModelProxyQuerySelect

/-! Match the call frame, including the holder and the original
target. There is no additional receiver argument for has. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.QueryView
open Objects (Heap ObjectId Outcome Key)
open Objects.Proxies.Presence (keyValue)
open Flow (Runs)
open Flow.Linear (machine effect sequence runs_iff)
open Test262.ProxyForward (trapId handlerId targetId)
open Test262.ProxyQuery (Section Program Query Origin Memory Trap View Wanted realm view original)
open Test262.GeneratorMeta (num flag)
open ProxyTransit (V Code Fixed named)
variable {s : Section} {v : View} {h t : Memory} {k : Key} {a : V}
open Test262.ProxyQuery (callback casesFor member getAccessor Target)

theorem callback_effect (s : Section) (id self args h) :
    effect (dispatch s id self args) h = callback s h id self args := by
  dsimp only [dispatch,callback]
  by_cases live : id = trapId ∧ self = .object handlerId
  · rw [ite_eq_left live,guard,ite_eq_left live]
    dsimp only [bind,Option.bind,pure]
    rcases args with _|⟨o,_|⟨k,left⟩⟩
    · cases s.trap with | none => rfl | some t => cases t <;> rfl
    · cases s.trap with | none => rfl | some t => cases t <;> cases o <;> rfl
    cases s.trap with
    | none => rfl
    | some kind =>
      cases o with
      | primitive | symbol => cases kind <;> rfl
      | object target =>
        by_cases right : target = targetId
        · rcases left with _|⟨r,_|_⟩ <;> cases kind <;> try rfl
          · rw [invoke,ite_eq_left right]
            dsimp only
            rw [guard,ite_eq_left right]
            exact includes _ _ _
          · rw [invoke,ite_eq_left right]
            dsimp only
            rw [guard,ite_eq_left right]
            exact first_row _ _ _
        · rcases left with _|⟨r,_|_⟩ <;> cases kind <;> try rfl
          all_goals
            rw [invoke,ite_eq_right right]
            dsimp only
            rw [guard,ite_eq_right right]; rfl
  · rw [ite_eq_right live,guard,ite_eq_right live]
    rfl

theorem static_call (s : Section) (id self args) : Fixed (dispatch s id self args) := by
  intro h a t run
  rw [runs_iff,dispatch] at run
  by_cases live : id = trapId ∧ self = .object handlerId
  · rw [ite_eq_left live] at run
    rcases args with _|⟨o,_|⟨k,left⟩⟩
    · cases eq : s.trap <;> rw [eq] at run
      · cases run
      · rename_i kind
        cases kind <;> cases run
    · cases eq : s.trap <;> rw [eq] at run
      · cases run
      · rename_i kind
        cases kind <;> cases o <;> cases run
    cases eq : s.trap <;> rw [eq] at run
    · cases run
    rename_i kind
    cases o with
    | primitive | symbol => cases kind <;> cases run
    | object target =>
      rcases left with _|⟨r,_|_⟩ <;> cases kind <;> try cases run
      all_goals
        rw [invoke] at run
        by_cases right : target = targetId
        · rw [ite_eq_left right] at run
          first | rw [first_row] at run | rw [includes] at run
          cases run
          rfl
        · rw [ite_eq_right right] at run
          cases run
  · rw [ite_eq_right live] at run; cases run

theorem getter (target : Target) : ProxyTransit.Inert (getAccessor target) := by
  intro id self args h
  unfold getAccessor
  by_cases ok : id = Test262.ProxyQuery.getterId ∧ args = []
  · rw [ite_eq_left ok]
    cases target <;> rfl
  · rw [ite_eq_right ok]

end JsProof.JSCert.Registered.QueryView
