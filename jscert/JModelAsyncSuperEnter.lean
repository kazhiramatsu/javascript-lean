import JModelAsyncMachine
import Test262AsyncLiteralSuper

/-!
Super lookup uses the home object's current prototype. Keep the object
literal construction, retrieval of the method, frame creation, and call
separate so the client can examine the heap before and after dispatch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.SuperPrefix
open Test262 AsyncMachine Flow.Linear
open AsyncLiteralSuper (pair prefixRun Entered)
open LiteralSuper (Layout Store)
open GeneratorMeta (unpack repack)

variable {W : Type} {w : W} {mode : Bool} {p : AsyncLiteralSuper.Program} {l : Layout}
  {f : LiteralSuper.Frame} {t : Store} {s : Values.Text}

def Opens (w : W) (mode : Bool) (p : AsyncLiteralSuper.Program) (l : Layout) (f : LiteralSuper.Frame) (t : Store) :=
  ∃ h id, Ends (observe fun _ : W => LiteralSuper.build mode (pair p)) w (l,h) w ∧
    Ends (Cell.right.embed (Flow.Plan.action
      (fun u => LiteralSuper.plain u l.home (GeneratorMeta.key "method")) "method lookup"))
      (w,h) (.object id) (w,t) ∧
    Ends (Cell.right.embed (insist (l.fn == id) (observe fun u =>
      LiteralSuper.frame u id l.home []))) (w,t) f (w,t)

theorem opens_iff : Opens w mode p l f t ↔ AsyncLiteralSuper.begin mode p = some (l,f,t) := by
  constructor
  · rintro ⟨_,id,built,get,frame⟩
    obtain ⟨key,created⟩ := checked.mp (preserved.mp frame).2
    have guardOk : (guard ((l.fn == id) = true) : Option Unit) = some () := by
      exact ite_eq_left key
    exact repack (observe_iff.mp built).1 (repack (action_iff.mp (preserved.mp get).2)
      (repack guardOk (repack (observe_iff.mp created).1 rfl)))
  · intro start
    obtain ⟨⟨b,u⟩,built,run⟩ := unpack start
    obtain ⟨⟨v,a⟩,get,run⟩ := unpack run
    cases v with
    | object id =>
      obtain ⟨_,checkedId,run⟩ := unpack run
      obtain ⟨k,created,done⟩ := unpack run
      cases done
      exact ⟨u,id,observe_iff.mpr ⟨built,rfl⟩,preserved.mpr ⟨rfl,action_iff.mpr get⟩,
        preserved.mpr ⟨rfl,checked.mpr ⟨AsyncEdge.guard_true checkedId,
          observe_iff.mpr ⟨created,rfl⟩⟩⟩⟩
    | _ => cases run

def Calls (w : W) (mode : Bool) (p : AsyncLiteralSuper.Program) (l : Layout) (f : LiteralSuper.Frame)
    (t : Store) (s : Values.Text) :=
  ∃ h, Opens w mode p l f h ∧ Ends
    (Cell.right.embed (Flow.Plan.action (LiteralSuper.runFrame f) "super invocation"))
    (w,h) (.primitive (.text s)) (w,t)

theorem calls_iff : Calls w mode p l f t s ↔ prefixRun mode p = some (l,f,t,s) := by
  constructor
  · rintro ⟨_,opened,call⟩
    exact repack (opens_iff.mp opened) (repack (action_iff.mp (preserved.mp call).2) rfl)
  · intro ok
    obtain ⟨u,started,ran⟩ := AsyncLiteralSuper.actual_frame ok
    exact ⟨u,opens_iff.mpr started,preserved.mpr ⟨rfl,action_iff.mpr ran⟩⟩

theorem observed (h : Calls w mode p l f t s) :
    s = p.returned ∧ Entered p l f t :=
  AsyncLiteralSuper.precise (calls_iff.mp h)

end JsProof.JSCert.Registered.SuperPrefix
