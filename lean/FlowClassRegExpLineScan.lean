import FlowClassLinearScope
import ObjectRegExpEvalLine

/-! One UTF-16 unit per step. In particular, an escaped terminator
    rejects a literal before the scanner may consume a closing slash. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.RegExpLine
open Objects
open Objects.RegExpLine
open Values (Text)
open Linear (effect sequence machine emit insist)
variable {W S : Type}

def walk (m : Mode) : Text → Linear.Code W End
  | [] => .done .other
  | c :: cs => .read fun _ =>
    if Terminator c then .done (.line m c)
    else match advance m c with
      | .comment => .done .other
      | .close => .done (.slash cs)
      | .more next => walk next cs

theorem walk_effect (m s) (w : W) :
    effect (walk m s) w = some (scan m s,w) := by
  induction s generalizing m with
  | nil => rfl
  | cons c cs ih =>
    rw [walk,effect,scan]
    by_cases isEnd : Terminator c
    · rw [ite_eq_left isEnd,ite_eq_left isEnd]
      rfl
    rw [ite_eq_right isEnd,ite_eq_right isEnd]
    cases advance m c with
    | more n => exact ih n
    | _ => rfl

theorem walk_iff {m s w t result} :
    Runs machine (walk m s) (w : W) result t ↔ Walk m s result ∧ w = t := by
  rw [Linear.runs_iff,walk_effect,Option.some.injEq,Prod.mk.injEq,scan_iff]

def recognize : Text → Linear.Code W (Option (Mode × Nat))
  | 47 :: body =>
    if body.all scalar then (walk .first body).bind fun
      | .line m c => .done (some (m,c))
      | _ => .done none
    else .done none
  | _ => .done none

theorem recognize_effect (s) (w : W) :
    effect (recognize s) w = some (classify s,w) := by
  cases s with
  | nil => rfl
  | cons hd body =>
    by_cases lead : hd = 47
    · subst hd
      rw [recognize,classify]
      cases body.all scalar
      · rfl
      rw [ite_eq_left rfl,sequence,walk_effect]
      cases scan .first body <;> rfl
    rw [recognize,classify]
    all_goals first | rfl | exact fun _ h => lead (List.cons.inj h).1

theorem recognize_iff {s m c t} {w : W} :
    Runs machine (recognize s) w (some (m,c)) t ↔ Rejected s m c ∧ w = t := by
  rw [Linear.runs_iff,recognize_effect,Option.some.injEq,Prod.mk.injEq,classify_iff]

end JsProof.Flow.RegExpLine
