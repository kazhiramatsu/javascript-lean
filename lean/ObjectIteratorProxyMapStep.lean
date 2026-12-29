import ObjectIteratorProxyMap

/-! One suspended map activation with an observable iterator close.
Next never needs an inner iterator. The two return paths use different
phases for calls to the return method of the underlying iterator. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Iteration.ProxyMap
open Helper (Cell Memory Answer Closure Request phase completed finish finishClose)
variable {S : Type}

def resume (px : Proxies.Hooks (Cell S)) (f : Closure (Cell S))
    (fn index proto : Nat) (h : Memory S) (q : Request) : Option (Answer S) :=
  match h.extra.phase,q with
  | .executing,_ => some (.typeError,h)
  | .completed,_ => some (completed proto h)
  | .suspendedYield (some _),_ => none
  | .suspendedStart,.leave =>
    (close px f.hooks (phase h .completed) f.outer.iterator (.normal ())).map (finishClose proto)
  | .suspendedYield none,.leave =>
    (close px f.hooks (phase h .executing) f.outer.iterator (.normal ())).map (finishClose proto)
  | .suspendedStart,.next | .suspendedYield none,.next =>
    (work px f fn index (phase h .executing)).map (finish proto)

inductive Resumed (px : Proxies.Hooks (Cell S)) (f : Closure (Cell S))
    (fn index proto : Nat) (h : Memory S) : Request → Answer S → Prop where
  | busy : h.extra.phase = .executing → Resumed px f fn index proto h q (.typeError,h)
  | stopped : h.extra.phase = .completed → Resumed px f fn index proto h q (completed proto h)
  | before : h.extra.phase = .suspendedStart →
      Closed px f.hooks (phase h .completed) f.outer.iterator (.normal ()) z →
      Resumed px f fn index proto h .leave (finishClose proto z)
  | after : h.extra.phase = .suspendedYield none →
      Closed px f.hooks (phase h .executing) f.outer.iterator (.normal ()) z →
      Resumed px f fn index proto h .leave (finishClose proto z)
  | advance : (h.extra.phase = .suspendedStart ∨ h.extra.phase = .suspendedYield none) →
      Worked px f fn index (phase h .executing) z →
      Resumed px f fn index proto h .next (finish proto z)

variable {px : Proxies.Hooks (Cell S)} {f : Closure (Cell S)} {fn index proto : Nat}
  {h : Memory S} {q : Request} {out : Answer S}

theorem resume_iff : resume px f fn index proto h q = some out ↔
    Resumed px f fn index proto h q out := by
  constructor
  · intro ok
    unfold resume at ok
    cases st : h.extra.phase <;> rw [st] at ok
    case executing => cases ok; exact .busy st
    case completed => cases ok; exact .stopped st
    case suspendedStart =>
      cases q with
      | leave =>
        obtain ⟨_,step,rfl⟩ := Assign.map_some ok
        exact .before st (close_iff.mp step)
      | next =>
        obtain ⟨_,step,rfl⟩ := Assign.map_some ok
        exact .advance (Or.inl st) (work_iff.mp step)
    case suspendedYield inner =>
      cases inner with
      | some => cases ok
      | none =>
        cases q with
        | leave =>
          obtain ⟨_,step,rfl⟩ := Assign.map_some ok
          exact .after st (close_iff.mp step)
        | next =>
          obtain ⟨_,step,rfl⟩ := Assign.map_some ok
          exact .advance (Or.inr st) (work_iff.mp step)
  · intro ok
    unfold resume
    cases ok with
    | busy st | stopped st => rw [st]
    | before st closed | after st closed => rw [st]; dsimp only; rw [close_iff.mpr closed]; rfl
    | advance st step =>
      cases st with
      | inl active | inr active => rw [active]; dsimp only; rw [work_iff.mpr step]; rfl

theorem ordinary_work (simple : ∀ t, px.link t f.outer.iterator = .ordinary) :
    work px f fn index h =
      (Helper.drive f h ⟨⟨.map fn,index⟩,none⟩ 1).map Prod.snd := by
  rw [work,Helper.drive,Helper.tick]
  dsimp only [Helper.action]
  cases step f.hooks true f.outer h with
  | none => rfl
  | some event =>
    obtain ⟨status,t⟩ := event
    cases status with
    | failed | exhausted => rfl
    | item v =>
      dsimp only [Option.bind,perform,Helper.outerResult,Helper.accept,Helper.callback]
      cases Helper.callUser f t fn v index with
      | mk tag u =>
        cases tag with
        | normal => rfl
        | typeError | throwValue =>
          dsimp only [result,Helper.unwind]
          rw [ordinary_close (simple u)]
          cases Assignment.Closing.close f.hooks u f.outer.iterator _ with
          | none => rfl
          | some z => cases z; rfl

end JsProof.Objects.Iteration.ProxyMap
