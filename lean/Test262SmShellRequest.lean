import Test262SmShellFrame

/-!
The outer shell requests one delegated result and retains the complete ordered protocol transcript. The two possible outer cursors update independently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmShell
open Values (Text)
open SmDelegate (Shape Route produced terminal receipt supply supplied)

def changes : List YieldDelegate.Event → Text
  | [] => []
  | event::es =>
    match event.query with
    | .call .iterator .. => 105 :: changes es
    | .call (.method .next) .. => 110 :: changes es
    | _ => changes es

def record (old : Frame) (c : Cursor) (a : ResultCell) :=
  receipt old.input.route c.first old.calls a.shape

def closeOrRelay (c : Cursor) (s : Frame) (a : ResultCell) (t : Frame) :
    ResultCell × Cursor × Frame :=
  let log := if s.input.observable then t.log ++ changes (record s c a).events else t.log
  let next := {t with log, calls := s.calls + 1}
  if a.shape.finished then
    (⟨terminal a.shape.value,false⟩,.closed,next)
  else
    (a,.waiting (c.redirect s.entry),next)

def request (s : Frame) (c : Cursor) : ResultCell × Cursor × Frame :=
  match c with
  | .closed => (⟨terminal none,false⟩,.closed,s)
  | _ =>
    let (a,t) := invoke s (delegateCall s c)
    closeOrRelay c s a t

inductive Requested (s : Frame) : Cursor → ResultCell × Cursor × Frame → Prop where
  | closed : Requested s .closed (⟨terminal none,false⟩,.closed,s)
  | openFrame (active : c ≠ .closed)
      (called : invoke s (delegateCall s c) = (a,t))
      (proof : YieldDelegate.Trace (supply s.input.route s.calls a.shape) ()
        (s.input.route.start c.first) (record s c a)) :
      Requested s c (closeOrRelay c s a t)

theorem request_iff {s c out} : request s c = out ↔ Requested s c out := by
  constructor
  · rintro rfl
    cases c with
    | closed => exact .closed
    | start =>
      rw [request] <;> try (intro bad;cases bad)
      cases step : invoke s (delegateCall s .start) with
      | mk a t => exact .openFrame (by intro bad;cases bad) step (supplied ..)
    | waiting saved =>
      rw [request] <;> try (intro bad;cases bad)
      cases step : invoke s (delegateCall s (.waiting saved)) with
      | mk a t => exact .openFrame (by intro bad;cases bad) step (supplied ..)
  · intro evidence
    cases evidence with
    | closed => rfl
    | openFrame active called _ =>
      cases c with
      | closed => exact False.elim (active rfl)
      | start | waiting => rw [request,called] <;> exact active

def update (s : Frame) (other : Bool) : ResultCell × Frame :=
  let (a,c,t) := request s (if other then s.sibling else s.primary)
  (a,if other then {t with sibling := c} else {t with primary := c})

def access (s : Frame) (who : Target) : ResultCell × Frame :=
  match who with
  | .inner => invoke s (visible s who)
  | _ =>
    match visible s who with
    | .native => update s (match who with | .sibling => true | _ => false)
    | replacement => invoke s replacement

theorem patched_forwarded {s : Frame} (entered : s.primary = .waiting true)
    (live : s.holding = .patched) :
    (access s .viaOriginal).1 = ⟨⟨none,none⟩,true⟩ ∧
    (access s .viaOriginal).2.nextIndex = s.nextIndex ∧
    (access s .viaOriginal).2.primary = .waiting true := by
  cases s
  dsimp only at entered live
  cases entered;cases live
  exact ⟨rfl,rfl,rfl⟩

theorem wrapper_events (s : Frame) (a : ResultCell) (c : Cursor) :
    changes (record s c a).events = if c.first then [105,110] else [110] := by
  cases c <;> cases eq : a.shape.finished <;>
    unfold record receipt SmDelegate.queried <;> rw [eq] <;> rfl

end JsProof.Test262.SmShell
