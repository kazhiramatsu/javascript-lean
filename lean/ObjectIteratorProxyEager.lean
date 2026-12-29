import ObjectIteratorProxyGuard
import ObjectIteratorEagerLaws

/-! Eager iterator helpers with an observable Proxy on the iterator.
IteratorStepValue uses the captured next and ordinary result objects.
IteratorClose gets return from the iterator again in the current heap.
The ordinary theorem relates each budget to the original evaluator. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration.ProxyEager
open Eager (Cursor Transfer Result Exit failure truth exhausted proceed index)
open Assignment.Closing (Hooks returnKey invoke)
variable {S : Type}

def unwind (px : Proxies.Hooks S) (ops : Hooks S) (r : Record) (h : Heap S) (prior : Exit) :
    Option (Transfer S) := do
  let got ← Proxies.get px ops.call h r.iterator returnKey (.object r.iterator)
  let (exit,t) := Assignment.Closing.finish prior (invoke ops r.iterator got)
  return (.stop exit,t)

def answer (px : Proxies.Hooks S) (ops : Hooks S) (r : Record) (c : Cursor) (v : Value) (h : Heap S) (w : Value) :
    Option (Transfer S) :=
  match c.op with
  | .every _ =>
    if Properties.truthy w then proceed h c.op c.index else unwind px ops r h (truth false)
  | .someTrue _ =>
    if Properties.truthy w then unwind px ops r h (truth true) else proceed h c.op c.index
  | .find _ =>
    if Properties.truthy w then unwind px ops r h (.normal (.value v)) else proceed h c.op c.index
  | .forEach _ => proceed h c.op c.index
  | .reduce fn (some _) => proceed h (.reduce fn (some w)) c.index
  | _ => none

def callback (px : Proxies.Hooks S) (ops : Hooks S) (r : Record) (c : Cursor) (v : Value) (h : Heap S)
    (fn : ObjectId) (args : List Value) : Option (Transfer S) :=
  match ops.call fn .undef args h with
  | (.throwValue e,t) => unwind px ops r t (.throwValue e)
  | (.typeError,t) => unwind px ops r t .typeError
  | (.normal w,t) => answer px ops r c v t w

def accept (px : Proxies.Hooks S) (ops : Hooks S) (r : Record) (c : Cursor) (h : Heap S) (v : Value) :
    Option (Transfer S) :=
  match c.op with
  | .every fn | .someTrue fn | .find fn | .forEach fn =>
    callback px ops r c v h fn [v,index c.index]
  | .reduce fn none => proceed h (.reduce fn (some v)) c.index
  | .reduce fn (some a) => callback px ops r c v h fn [a,v,index c.index]
  | .collect rev => proceed h (.collect (v :: rev)) c.index

def after (px : Proxies.Hooks S) (ops : Hooks S) (r : Record) (c : Cursor) : Move × Heap S → Option (Transfer S)
  | (.failed _ why,h) => some (.stop (failure why),h)
  | (.exhausted,h) => some (.stop (exhausted c.op),h)
  | (.item v,h) => accept px ops r c h v

def tick (px : Proxies.Hooks S) (ops : Hooks S) (r : Record) (h : Heap S) (c : Cursor) : Option (Transfer S) :=
  (step ops true r h).bind (after px ops r c)

def drive (px : Proxies.Hooks S) (ops : Hooks S) (r : Record) (h : Heap S) (c : Cursor) :
    Nat → Option (Outcome S Eager.Result)
  | 0 => none
  | n+1 => do
    let (event,t) ← tick px ops r h c
    match event with
    | .more next => drive px ops r t next n
    | .stop exit => return (exit,t)

inductive Transition (px : Proxies.Hooks S) (ops : Hooks S) (r : Record) (h : Heap S) (c : Cursor) : Transfer S → Prop where
  | failed (obtained : Moved ops true r h (.failed stage cause,t)) :
      Transition px ops r h c (.stop (failure cause),t)
  | done (obtained : Moved ops true r h (.exhausted,t)) :
      Transition px ops r h c (.stop (exhausted c.op),t)
  | item (obtained : Moved ops true r h (.item v,t))
      (used : accept px ops r c t v = some out) : Transition px ops r h c out

inductive Reaches (px : Proxies.Hooks S) (ops : Hooks S) (r : Record) :
    Heap S → Cursor → Nat → Outcome S Eager.Result → Prop where
  | done (last : Transition px ops r h c (.stop exit,t)) : Reaches px ops r h c 1 (exit,t)
  | more (first : Transition px ops r h c (.more next,t)) (rest : Reaches px ops r t next n result) :
      Reaches px ops r h c (n+1) result

variable {px : Proxies.Hooks S} {ops : Hooks S} {r : Record} {h t : Heap S} {c : Cursor}
  {out : Transfer S} {z : Outcome S Eager.Result} {budget n : Nat}

theorem tick_iff : tick px ops r h c = some out ↔ Transition px ops r h c out := by
  constructor
  · intro ok
    obtain ⟨⟨status,t⟩,got,used⟩ := Assign.bind_some_iff.mp ok
    cases status with
    | failed => cases used; exact .failed (step_iff.mp got)
    | exhausted => cases used; exact .done (step_iff.mp got)
    | item => exact .item (step_iff.mp got) used
  · intro valid
    cases valid with
    | failed got | done got => rw [tick,got.run];rfl
    | item got used => rw [tick,got.run];exact used

theorem Reaches.run (ok : Reaches px ops r h c n z) (enough : n ≤ budget) :
    drive px ops r h c budget = some z := by
  induction ok generalizing budget with
  | done last =>
    cases budget with
    | zero => cases enough
    | succ => rw [drive,tick_iff.mpr last];rfl
  | more first _ ih =>
    cases budget with
    | zero => cases enough
    | succ => rw [drive,tick_iff.mpr first];exact ih (Nat.le_of_succ_le_succ enough)

theorem drive_iff :
    drive px ops r h c budget = some z ↔ ∃ k, k ≤ budget ∧ Reaches px ops r h c k z := by
  constructor
  · intro ok
    induction budget generalizing h c with
    | zero => cases ok
    | succ n ih =>
      obtain ⟨⟨event,t⟩,got,rest⟩ := Assign.bind_some_iff.mp ok
      cases event with
      | more next =>
        obtain ⟨k,le,reached⟩ := ih rest
        exact ⟨k+1,Nat.succ_le_succ le,.more (tick_iff.mp got) reached⟩
      | stop exit =>
        cases rest
        exact ⟨1,Nat.succ_le_succ (Nat.zero_le _),.done (tick_iff.mp got)⟩
  · rintro ⟨_,enough,reached⟩
    exact reached.run enough

theorem drive_monotone {more} (ok : drive px ops r h c budget = some z) (le : budget ≤ more) :
    drive px ops r h c more = some z := by
  obtain ⟨_,first,reached⟩ := drive_iff.mp ok
  exact reached.run (Nat.le_trans first le)

theorem unwind_ordinary (simple : px.link h r.iterator = .ordinary) (prior : Exit) :
    unwind px ops r h prior = Eager.unwind ops r h prior := by
  rw [unwind,Proxies.get,Proxies.dispatch,simple,Eager.unwind,Assignment.Closing.close]
  cases Objects.get ops.call h r.iterator returnKey (.object r.iterator) h.nodes.length <;> rfl

theorem answer_ordinary (simple : px.link h r.iterator = .ordinary) (v w : Value) :
    answer px ops r c v h w = Eager.answer ops r c v h w := by
  unfold answer Eager.answer
  cases c.op
  case reduce _ acc => cases acc <;> rfl
  all_goals first | rfl | simp only [unwind_ordinary simple]

theorem callback_ordinary (simple : ∀ t, px.link t r.iterator = .ordinary)
    (v : Value) (fn : ObjectId) (args : List Value) :
    callback px ops r c v h fn args = Eager.callback ops r c v h fn args := by
  unfold callback Eager.callback
  cases ops.call fn .undef args h with
  | mk result t => cases result <;> first | exact unwind_ordinary (simple t) _ | exact answer_ordinary (simple t) _ _

theorem tick_ordinary (simple : ∀ t, px.link t r.iterator = .ordinary) :
    tick px ops r h c = Eager.tick ops r h c := by
  rw [tick,Eager.tick]
  cases step ops true r h with
  | none => rfl
  | some pair =>
    obtain ⟨status,t⟩ := pair
    cases status with
    | failed | exhausted => rfl
    | item v =>
      change accept px ops r c t v = Eager.accept ops r c t v
      unfold accept Eager.accept
      cases c.op
      case reduce _ acc => cases acc <;> first | rfl | simp only [callback_ordinary simple]
      all_goals first | rfl | simp only [callback_ordinary simple]

theorem ordinary (simple : ∀ t, px.link t r.iterator = .ordinary) :
    drive px ops r h c budget = Eager.drive ops r h c budget := by
  induction budget generalizing h c with
  | zero => rfl
  | succ n ih =>
    rw [drive,Eager.drive,tick_ordinary simple]
    cases Eager.tick ops r h c with
    | none => rfl
    | some pair =>
      obtain ⟨event,t⟩ := pair
      cases event with
      | stop => rfl
      | more next => exact ih (h := t) (c := next)

end JsProof.Objects.Iteration.ProxyEager
