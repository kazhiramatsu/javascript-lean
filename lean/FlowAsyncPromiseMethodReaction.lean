import FlowAsyncPromiseMethodBody
import Test262PromiseMethodPost

/-! Finally invokes a zero-argument callback. Only its fulfillment
    schedules a restore thunk. The handler of a rejected cleanup
    propagates the new rejection to the outer capability instead. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseMethodComposition
open Async (Outcome)
open PromiseMethod (World Pair Link Job)
open Flow (Runs)

open PromiseMethod (Handler)

def cleaned (dest : Pair) (original : Outcome) : Outcome → Small Unit
  | .rejected e => attempt dest (.rejected e)
  | .fulfilled replacement =>
    (immediate false replacement).bind fun id =>
      (update fun t => PromiseMethod.beforeThen t id).bind fun _ =>
        .read fun w => .write w.allocate <|
          (update fun u => u.listen id w.fresh.dest (.restore w.fresh original)).bind fun _ =>
            attempt dest (.fulfilled (.promise w.fresh.dest))

def cleanup (dest : Pair) (r : Outcome) : Handler → Small Unit
  | .absent => attempt dest r
  | h => (callback {} h).bind (cleaned dest r)

def restore (dest : Pair) (original : Outcome) : Outcome → Small Unit
  | .fulfilled _ => attempt dest original
  | .rejected e => attempt dest (.rejected e)

def reaction (cap : Pair) (r : Outcome) (link : Link) : Small Unit :=
  .read fun s => .write (s.log (.handler cap.dest r)) <|
    match link with
    | .thenPair ok err => respond cap r (if r.isRejection then err else ok)
    | .cleanup h => cleanup cap r h

def handle : Job → Small Unit
  | (.reaction cap link,r) => reaction cap r link
  | (.restore cap original,r) => restore cap original r
  | (.forward target ignored,r) => forward target ignored r
  | (.assimilate dest receiver method,.fulfilled (.scalar .undef)) =>
    assimilate dest receiver method
  | _ => .blocked "unexpected assimilation payload"

theorem cleaned_exact (s : World) (dest : Pair) (original r : Outcome) :
    Changes (cleaned dest original r) s (PromiseMethod.cleaned s dest original r) := by
  cases r with
  | rejected => exact attempt_exact _ _ _
  | fulfilled =>
    rw [cleaned,PromiseMethod.cleaned]
    apply Gives.thenDo (immediate_exact _ _ _)
    intro id t
    apply Changes.thenDo (Changes.update _)
    intro w
    apply Changes.read
    apply Changes.write
    apply Changes.thenDo (Changes.update _)
    exact fun _ => attempt_exact _ _ _

theorem cleanup_exact (s : World) (dest : Pair) (r : Outcome) (h : Handler) :
    Changes (cleanup dest r h) s (PromiseMethod.cleanup s dest r h) := by
  cases h with
  | absent => exact attempt_exact _ _ _
  | done | callback =>
    dsimp only [cleanup,PromiseMethod.cleanup]
    apply Gives.thenDo (callback_exact _ _ _)
    exact fun _ _ => cleaned_exact _ _ _ _

theorem restore_exact (s : World) (dest : Pair) (original r : Outcome) :
    Changes (restore dest original r) s (PromiseMethod.restore s dest original r) := by
  cases r <;> exact attempt_exact _ _ _

theorem reaction_exact (s : World) (cap : Pair) (r : Outcome) (link : Link) :
    Changes (reaction cap r link) s (PromiseMethod.reaction s cap r link) := by
  apply Changes.read
  apply Changes.write
  cases link with
  | thenPair => exact respond_exact _ _ _ _
  | cleanup => exact cleanup_exact _ _ _ _

theorem handle_exact (s : World) (j : Job) :
    Changes (handle j) s (PromiseMethod.handle s j) := by
  obtain ⟨tag,r⟩ := j
  cases tag with
  | reaction => exact reaction_exact _ _ _ _
  | restore => exact restore_exact _ _ _ _
  | forward => exact forward_exact _ _ _ _
  | assimilate =>
    cases r with
    | rejected => exact Changes.fail
    | fulfilled v =>
      cases v with
      | scalar d => cases d <;> first | exact Changes.fail | exact assimilate_exact _ _ _ _
      | _ => exact Changes.fail

theorem also_ignored {s t : World} {cap : Pair} {r : Outcome}
    (first : Runs smallVM (attempt cap r) s () t) (later : Outcome) :
    Runs smallVM (attempt cap later) t () t :=
  (attempt_exact _ _ _).mpr (PromiseMethod.ignored
    (PromiseMethod.committed ((attempt_exact _ _ _).mp first)) later)

end JsProof.Test262.PromiseMethodComposition
