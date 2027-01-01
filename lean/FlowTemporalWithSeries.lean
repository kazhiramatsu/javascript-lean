import FlowTemporalWithCall

/-!
Compose programs carrying an explicit environment in addition to
the VM heap and calendar table. The split point under append is the
same intermediate environment, world and calendar store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWith
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At OptionAt put)
open TopLevel (Env)
open TemporalDense
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j id opt : ObjectId} {v z : DateValue} {r : TemporalMerge.Realm}
  {strict reject : Bool} {p : Params} {e f g : Env}
  {target : Object} {fields : Fields} {args : List V} {exp : TemporalMerge.Expected}

variable {α : Type} {xs ys : List α} {line : Env → α → Env → Plan S}

def statements (line : Env → α → Env → Plan S) : Env → List α → Env → Plan S
  | e,[],f => check fun _ _ => f = e
  | e,x::xs,f => choose fun g => seq (line e x g) (statements line g xs f)

theorem statements_append :
    Pass (statements line e (xs ++ ys) f) w a t b ↔
      ∃ g m l, Pass (statements line e xs g) w a m l ∧
        Pass (statements line g ys f) m l t b := by
  induction xs generalizing w a e with
  | nil =>
    rw [List.nil_append]
    constructor
    · exact fun ran => ⟨_,_,_,check_iff.mpr ⟨rfl,rfl,rfl⟩,ran⟩
    · rintro ⟨g,m,l,first,rest⟩
      rw [statements,check_iff] at first
      obtain ⟨rfl,rfl,rfl⟩ := first
      exact rest
  | cons x xs ih =>
    rw [List.cons_append,statements,choose_iff]
    constructor
    · rintro ⟨g,ran⟩
      obtain ⟨m,l,one,rest⟩ := seq_iff.mp ran
      obtain ⟨h,u,z,pre,post⟩ := ih.mp rest
      exact ⟨h,u,z,choose_iff.mpr ⟨g,seq_iff.mpr ⟨m,l,one,pre⟩⟩,post⟩
    · rintro ⟨h,u,z,pre,post⟩
      obtain ⟨g,ran⟩ := choose_iff.mp pre
      obtain ⟨m,l,one,rest⟩ := seq_iff.mp ran
      exact ⟨g,seq_iff.mpr ⟨m,l,one,ih.mpr ⟨h,u,z,rest,post⟩⟩⟩

end JsProof.Test262.TemporalWith
