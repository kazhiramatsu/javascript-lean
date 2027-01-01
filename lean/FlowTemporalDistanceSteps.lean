import FlowTemporalDistanceDomain

/-!
Interleaved declarations and distance checks. Composing any two
sublists shares the live lexical environment, world and calendar state.
The append law has no admission hypothesis.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDistanceComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host Call)
open TopLevel (Env)
open TemporalDense
open Values (Text)
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {v z : DateValue} {d : Shift.Amount} {r : Host} {strict opt : Bool} {c : Context}
  {e f g : Env} {msg : Text} {target : Object}
open TemporalDistance (Action)
variable {xs ys : List Action} {x : Call}

open TemporalMatrixComposition (statement statement_iff)

def action (strict : Bool) (r : Host) (c : Context) (e f : Env) : Action → Plan S
  | .plain s => statement strict r c e f s
  | .assertion y => after (choose fun d => invoke strict r c e y d) fun _ _ => f = e

def steps (strict : Bool) (r : Host) (c : Context) : Env → List Action → Env → Plan S
  | e,[],f => check fun _ _ => f = e
  | e,y::ys,f => choose fun g => seq (action strict r c e g y) (steps strict r c g ys f)

theorem steps_iff (ok : xs.all allowed) :
    Pass (steps strict r c e xs f) w a t b ↔
    TemporalDistance.Executes strict r c e w a xs f t b := by
  induction xs generalizing e w a with
  | nil =>
    rw [steps,check_iff]
    constructor
    · rintro ⟨rfl,rfl,rfl⟩; exact .done
    · intro h; cases h; exact ⟨rfl,rfl,rfl⟩
  | cons y ys ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    rw [steps,choose_iff]
    constructor
    · rintro ⟨g,ran⟩
      obtain ⟨m,l,one,next⟩ := seq_iff.mp ran
      cases y with
      | plain s => exact .next ((statement_iff (stmt:=s) first).mp one) ((ih rest).mp next)
      | assertion z =>
        rw [action,after_iff,choose_iff] at one
        obtain ⟨⟨_,call⟩,rfl⟩ := one
        exact .assertion (invoke_iff.mp call) ((ih rest).mp next)
    · intro h
      cases h with
      | next ran last => exact ⟨_,seq_iff.mpr
          ⟨_,_,(statement_iff first).mpr ran,(ih rest).mpr last⟩⟩
      | assertion ran last => exact ⟨_,seq_iff.mpr
          ⟨_,_,after_iff.mpr ⟨choose_iff.mpr ⟨_,invoke_iff.mpr ran⟩,rfl⟩,(ih rest).mpr last⟩⟩

theorem steps_append :
    Pass (steps strict r c e (xs ++ ys) f) w a t b ↔
      ∃ g m l, Pass (steps strict r c e xs g) w a m l ∧ Pass (steps strict r c g ys f) m l t b := by
  induction xs generalizing w a e with
  | nil =>
    rw [List.nil_append]
    constructor
    · exact fun ran => ⟨_,_,_,check_iff.mpr ⟨rfl,rfl,rfl⟩,ran⟩
    · rintro ⟨g,m,l,first,rest⟩
      rw [steps,check_iff] at first
      obtain ⟨rfl,rfl,rfl⟩ := first
      exact rest
  | cons x xs ih =>
    rw [List.cons_append,steps,choose_iff]
    constructor
    · rintro ⟨g,ran⟩
      obtain ⟨m,l,one,rest⟩ := seq_iff.mp ran
      obtain ⟨h,u,z,pre,post⟩ := ih.mp rest
      exact ⟨h,u,z,choose_iff.mpr ⟨g,seq_iff.mpr ⟨m,l,one,pre⟩⟩,post⟩
    · rintro ⟨h,u,z,pre,post⟩
      obtain ⟨g,ran⟩ := choose_iff.mp pre
      obtain ⟨m,l,one,rest⟩ := seq_iff.mp ran
      exact ⟨g,seq_iff.mpr ⟨m,l,one,ih.mpr ⟨h,u,z,rest,post⟩⟩⟩

end JsProof.Test262.TemporalDistanceComposition
