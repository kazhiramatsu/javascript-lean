import Test262AsyncGeneratorDrainComplete

/-!
All finite prefixes satisfy FIFO conservation, even if the first
return never settles. Only a call introduces a new request id.
A malformed subscription or callback gives no derivation.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncGeneratorDrain
open Async (Outcome unitResult)

open AsyncGeneratorRequests (Record)

def Input.ids : Input → List Nat
  | .call r => [r.id]
  | _ => []

def View.ids (s : View) := s.pending.map Request.id

theorem Turn.order {s e t rs} (h : Turn s e t rs) :
    rs.map Prod.fst ++ t.ids = s.ids ++ e.ids := by
  cases h with
  | idle k => exact k.order
  | queue =>
    dsimp only [View.ids,Input.ids]
    rw [List.map_cons,List.map_append]
    rfl
  | subscribe => dsimp only [Input.ids]; rw [List.append_nil]; rfl
  | abrupt k | resume k =>
    dsimp only [View.ids,Input.ids]
    rw [List.append_nil,List.map_cons,List.cons_append,k.order]
    rfl

inductive Trace : View → List Input → View → List Record → Prop
  | nil (s : View) : Trace s [] s []
  | cons {s e t rs es u more} : Turn s e t rs → Trace t es u more →
      Trace s (e :: es) u (rs ++ more)

theorem Trace.order {s es t rs} (h : Trace s es t rs) :
    rs.map Prod.fst ++ t.ids = s.ids ++ es.flatMap Input.ids := by
  induction h with
  | nil => rw [List.flatMap_nil,List.append_nil]; rfl
  | cons turn _ ih =>
    rw [List.map_append,List.append_assoc,ih,← List.append_assoc,turn.order,
      List.flatMap_cons,List.append_assoc]

def run (s : State) : List Input → Option (State × List Record)
  | [] => some (s,[])
  | e :: es => do
    let (t,out) ← step s e
    let (u,more) ← run t es
    return (u,out ++ more)

theorem run_sound {s es t rs} (a : s.Valid) (h : run s es = some (t,rs)) :
    t.Valid ∧ Trace s.view es t.view rs := by
  induction es generalizing s rs with
  | nil => cases h; exact ⟨a,.nil _⟩
  | cons e es ih =>
    rw [run] at h
    obtain ⟨⟨_,_⟩,first,tail⟩ := AsyncEdge.bind_some h
    obtain ⟨⟨_,_⟩,rest,done⟩ := AsyncEdge.bind_some tail
    cases done
    obtain ⟨valid,turn⟩ := sound a first
    obtain ⟨ok,k⟩ := ih valid rest
    exact ⟨ok,.cons turn k⟩

theorem run_complete {s : State} {es u rs} (a : s.Valid) (h : Trace s.view es u rs) :
    ∃ t, run s es = some (t,rs) ∧ t.view = u := by
  generalize eq : s.view = v at h
  induction h generalizing s with
  | nil => exact ⟨s,rfl,eq⟩
  | cons turn _ ih =>
    rw [← eq] at turn
    obtain ⟨t,first,b,view⟩ := complete a turn
    obtain ⟨u,rest,same⟩ := ih b view
    refine ⟨u,?_,same⟩
    rw [run,first]
    dsimp only [bind,Option.bind]
    rw [rest]
    rfl

theorem run_iff {s : State} (a : s.Valid) {es v rs} :
    (∃ t, run s es = some (t,rs) ∧ t.view = v) ↔ Trace s.view es v rs := by
  constructor
  · rintro ⟨t,ok,rfl⟩
    exact (run_sound a ok).2
  · exact run_complete a

theorem fifo {es t rs} (h : run {} es = some (t,rs)) :
    rs.map Prod.fst ++ t.view.ids = es.flatMap Input.ids :=
  (run_sound (fun _ => rfl) h).2.order

end JsProof.Test262.AsyncGeneratorDrain
