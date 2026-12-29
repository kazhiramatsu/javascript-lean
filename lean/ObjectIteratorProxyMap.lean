import ObjectIteratorProxyGuard
import ObjectIteratorLazy

/-! ES2025 §27.1.4.8 with an observable Proxy on the source
iterator. The captured next method is reused. Closing after a mapper
failure looks up return on the current iterator, even if that lookup
throws. A failed IteratorStepValue exits without that lookup. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Iteration.ProxyMap
open Assignment.Closing (Hooks returnKey invoke)
open Helper (Cell Memory Segment Closing Answer Closure)
variable {S A : Type}

def close (px : Proxies.Hooks S) (ops : Hooks S) (h : Heap S)
    (i : ObjectId) (pending : Completion A) : Option (Outcome S A) := do
  let got ← Proxies.get px ops.call h i returnKey (.object i)
  return Assignment.Closing.finish pending (invoke ops i got)

def Closed (px : Proxies.Hooks S) (ops : Hooks S) (h : Heap S)
    (i : ObjectId) (pending : Completion A) (out : Outcome S A) :=
  ∃ got, Proxies.get px ops.call h i returnKey (.object i) = some got ∧
    out = Assignment.Closing.finish pending (invoke ops i got)

theorem close_iff {px : Proxies.Hooks S} {ops h i} {pending : Completion A} {out} :
    close px ops h i pending = some out ↔ Closed px ops h i pending out := by
  constructor
  · intro ok
    obtain ⟨found,got,rest⟩ := Assign.bind_some_iff.mp ok
    exact ⟨found,got,(Option.some.inj rest).symm⟩
  · rintro ⟨_,first,rfl⟩
    rw [close,first]; rfl

theorem prior_throw {px : Proxies.Hooks S} {ops h i x} {out : Outcome S A}
    (ok : Closed px ops h i (.throwValue x) out) :
    ∃ got, Proxies.get px ops.call h i returnKey (.object i) = some got ∧
      out = (.throwValue x,(invoke ops i got).2) := by
  obtain ⟨got,read,rfl⟩ := ok
  exact ⟨got,read,rfl⟩

theorem ordinary_close {px : Proxies.Hooks S} {ops h i} {pending : Completion A}
    (simple : px.link h i = .ordinary) :
    close px ops h i pending = Assignment.Closing.close ops h i pending := by
  rw [close,Proxies.get,Proxies.dispatch,simple,Assignment.Closing.close]

def result (px : Proxies.Hooks (Cell S)) (f : Closure (Cell S)) :
    Answer S → Option (Segment S)
  | (.normal w,t) => some (.normal (some ⟨w,none⟩),t)
  | (.typeError,t) => close px f.hooks t f.outer.iterator .typeError
  | (.throwValue x,t) => close px f.hooks t f.outer.iterator (.throwValue x)

def perform (px : Proxies.Hooks (Cell S)) (f : Closure (Cell S)) (fn index : Nat) :
    Move × Memory S → Option (Segment S)
  | (.failed _ why,t) => some (Helper.failure why,t)
  | (.exhausted,t) => some (.normal none,t)
  | (.item v,t) => result px f (Helper.callUser f t fn v index)

def work (px : Proxies.Hooks (Cell S)) (f : Closure (Cell S)) (fn index : Nat) (h : Memory S) :=
  (step f.hooks true f.outer h).bind (perform px f fn index)

inductive Worked (px : Proxies.Hooks (Cell S)) (f : Closure (Cell S))
    (fn index : Nat) (h : Memory S) : Segment S → Prop where
  | exit : Moved f.hooks true f.outer h (.failed whereAt why,t) →
      Worked px f fn index h (Helper.failure why,t)
  | done : Moved f.hooks true f.outer h (.exhausted,t) →
      Worked px f fn index h (.normal none,t)
  | yieldValue : Moved f.hooks true f.outer h (.item v,t) →
      Helper.callUser f t fn v index = (.normal value,u) →
      Worked px f fn index h (.normal (some ⟨value,none⟩),u)
  | typeError : Moved f.hooks true f.outer h (.item v,t) →
      Helper.callUser f t fn v index = (.typeError,u) →
      Closed px f.hooks u f.outer.iterator .typeError z → Worked px f fn index h z
  | thrown : Moved f.hooks true f.outer h (.item v,t) →
      Helper.callUser f t fn v index = (.throwValue x,u) →
      Closed px f.hooks u f.outer.iterator (.throwValue x) z → Worked px f fn index h z

theorem work_iff {px : Proxies.Hooks (Cell S)} {f fn index h z} :
    work px f fn index h = some z ↔ Worked px f fn index h z := by
  constructor
  · intro ok
    obtain ⟨⟨event,t⟩,move,rest⟩ := Assign.bind_some_iff.mp ok
    have moved := step_iff.mp move
    cases event with
    | exhausted => cases rest; exact .done moved
    | failed => cases rest; exact .exit moved
    | item v =>
      rw [perform] at rest
      cases user : Helper.callUser f t fn v index with
      | mk tag u =>
        rw [user] at rest
        cases tag with
        | normal => cases rest; exact .yieldValue moved user
        | typeError => exact .typeError moved user (close_iff.mp rest)
        | throwValue => exact .thrown moved user (close_iff.mp rest)
  · intro ok
    cases ok with
    | exit moved | done moved => rw [work,step_iff.mpr moved]; rfl
    | yieldValue moved call =>
      rw [work,step_iff.mpr moved,Option.bind_some,perform,call]; rfl
    | typeError moved call closed | thrown moved call closed =>
      rw [work,step_iff.mpr moved,Option.bind_some,perform,call]
      exact close_iff.mpr closed

end JsProof.Objects.Iteration.ProxyMap
