import Test262AsyncForBindingExec
import Test262AsyncGenPost

/-!
One step can commit the destructuring result, enter its observer or do
neither. The first alternative connects the actual heap to the new pull
or close, including the reason for an abrupt close. The second verifies
the response of the promise and executes the user's observer.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForBinding
open Async (bind_some)
open Destructuring (State)

inductive Delta (p : Program) (helpers : Bool) (s t : World) : Prop where
  | same : t.start = s.start → t.stage = s.stage →
      AsyncGen.Segment 0 s.core t.core → Delta p helpers s t
  | bound {r : Exit} {d : State} :
      s.stage = .waiting → t.start = s.start → t.stage = .bound r d →
      (binding p helpers s.start.ref).run s.start.data = some (r,d) →
      advance p (s.core.push .resume) d r = some t.core → Delta p helpers s t
  | observed {r : Exit} {d final : State} {dest : Nat} {result : Async.Outcome} :
      s.stage = .bound r d → t.start = s.start → t.stage = .observed r d final →
      delivered p.form s.core r result = true →
      AsyncGen.observe (s.core.push .inspect) dest p.observer result = some t.core →
      after p r d = some final → Delta p helpers s t

variable {p : Program} {helpers : Bool} {s t : World}

theorem Delta.withCore {job : Job}
    (h : s.withCore (AsyncGen.handle (protocol p) s.core job) = some t) :
    Delta p helpers s t := by
  unfold World.withCore at h
  obtain ⟨_,frame,h⟩ := bind_some h
  cases h
  exact .same rfl rfl (AsyncGen.Segment.fromJob frame)

theorem Delta.inspected {dest : Nat} {result : Async.Outcome}
    (h : inspect p s dest result = some t) : Delta p helpers s t := by
  unfold inspect at h
  cases atStage : s.stage <;> rw [atStage] at h
  · cases h
  · rename_i r d
    dsimp only at h
    cases sent : delivered p.form s.core r result <;> rw [sent] at h
    · cases h
    · obtain ⟨_,_,h⟩ := bind_some h
      obtain ⟨_,_,h⟩ := bind_some h
      obtain ⟨_,host,h⟩ := bind_some h
      obtain ⟨_,final,h⟩ := bind_some h
      cases h
      exact .observed atStage rfl rfl sent host final
  · cases h

theorem Delta.binding {s : World}
    (h : bindInput p helpers { s with core := s.core.push .resume } = some t) :
    Delta p helpers s t := by
  unfold bindInput at h
  dsimp only at h
  cases atStage : s.stage <;> rw [atStage] at h
  · dsimp only at h
    obtain ⟨⟨r,d⟩,body,h⟩ := bind_some h
    obtain ⟨_,next,h⟩ := bind_some h
    cases h
    exact .bound atStage rfl rfl body next
  · cases h
  · cases h

theorem Delta.accepted {result : AsyncGen.IteratorResult} {item : Option AsyncGen.Item}
    (h : acceptItem p helpers { s with core := s.core.push .resume } result item = some t) :
    Delta p helpers s t := by
  cases item with
  | some item =>
    cases item with
    | object entries =>
      cases entries with
      | nil =>
        rw [acceptItem] at h
        obtain ⟨_,_,h⟩ := bind_some h
        exact binding h
      | cons => cases h
    | _ => cases h
  | none =>
    rw [acceptItem] at h
    obtain ⟨_,_,h⟩ := bind_some h
    dsimp only at h
    cases phase : s.stage <;> rw [phase] at h
    · cases h
    · rename_i r _
      cases r with
      | error e => cases h
      | ok v =>
        cases v
        obtain ⟨_,_,h⟩ := bind_some h
        obtain ⟨_,done,h⟩ := bind_some h
        cases h
        exact .same rfl phase.symm
          ((AsyncGen.Segment.push s.core .resume rfl rfl).trans (AsyncGen.Segment.finish done))
    · cases h

theorem Delta.received {direct : Option Nat} {item : Option AsyncGen.Item}
    {result : Async.Outcome} (h : receive p helpers s direct item result = some t) :
    Delta p helpers s t := by
  cases result with
  | rejected _ => cases h
  | fulfilled v =>
    cases v with
    | object obj =>
      unfold receive at h
      obtain ⟨_,_,h⟩ := bind_some h
      obtain ⟨_,_,h⟩ := bind_some h
      obtain ⟨_,_,h⟩ := bind_some h
      cases direct <;> obtain ⟨_,_,h⟩ := bind_some h <;> exact accepted h
    | _ => cases h

theorem handled {j : Job} (h : handle p helpers s j = some t) : Delta p helpers s t := by
  obtain ⟨k,r⟩ := j
  cases k with
  | resume | receive => rw [handle] at h; exact Delta.received h
  | inspect => rw [handle] at h; exact Delta.inspected h
  | _ => rw [handle] at h; exact Delta.withCore h

theorem Delta.input (h : Delta p helpers s t) : t.start = s.start := by
  cases h <;> assumption

theorem Delta.observed_frame {r d final} (h : Delta p helpers s t)
    (complete : s.stage = .observed r d final) : t.stage = .observed r d final := by
  cases h with
  | same _ preserved => exact preserved.trans complete
  | bound initial | observed initial => rw [complete] at initial; cases initial

end JsProof.Test262.AsyncForBinding
