import FlowTemporalMergeCall

/-!
The order of trials fixes the endpoint even across a mixture of
normal and abrupt completions. No allocation or exception is skipped
at an append boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMergeComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At OptionAt put)
open TopLevel (Env)
open TemporalDense
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j id opt : ObjectId} {v z : DateValue} {r : TemporalMerge.Realm}
  {strict reject : Bool} {p : Params} {e f g : Env}
  {target : Object} {fields : Fields} {args : List V} {exp : TemporalMerge.Expected}
open TemporalWith (Plan)
open TemporalMerge (Trial Ready)
variable {ctx : TemporalMerge.Program} {x : Trial} {xs ys : List Trial}
  {name : String}

def steps (r : TemporalMerge.Realm) (p : Params) (id opt : ObjectId)
    (v : DateValue) (xs : List Trial) : Plan S :=
  series (step r p id opt v) xs

theorem steps_iff :
    Pass (steps r p id opt v xs) w a t b ↔ TemporalMerge.Runs r p v id opt w a xs t b := by
  induction xs generalizing w a with
  | nil =>
    rw [steps,series,skip_iff]
    constructor
    · rintro ⟨rfl,rfl⟩; exact .done
    · intro h; cases h; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [steps,series,seq_iff]
    constructor
    · rintro ⟨u,l,run,tail⟩
      exact .more (step_iff.mp run) (ih.mp tail)
    · intro h
      cases h with
      | more run tail => exact ⟨_,_,step_iff.mpr run,ih.mpr tail⟩

theorem runs_append :
    TemporalMerge.Runs r p v id opt w a (xs ++ ys) t b ↔
    ∃ u l, TemporalMerge.Runs r p v id opt w a xs u l ∧
      TemporalMerge.Runs r p v id opt u l ys t b :=
  steps_iff.symm.trans (series_append.trans (exists_congr fun _ =>
    exists_congr fun _ => and_congr steps_iff steps_iff))

def history (r : TemporalMerge.Realm) (p : Params) (v : DateValue) :
    List Trial → World S → Calendars → Option (World S × Calendars)
  | [],w,a => some (w,a)
  | x::xs,w,a => do
    let (t,b) ← invoke r p v x w a
    history r p v xs t b

theorem history_image (ok : Pass (steps r p id opt v xs) w a t b) :
    history r p v xs w a = some (t,b) := by
  induction xs generalizing w a with
  | nil =>
    obtain ⟨rfl,rfl⟩ := skip_iff.mp ok
    rfl
  | cons x xs ih =>
    obtain ⟨m,l,one,more⟩ := seq_iff.mp ok
    exact Assign.bind_some_iff.mpr ⟨_,invoke_image one,ih more⟩

theorem history_exact (live : Ready r p v id opt w a) (ok : TemporalMerge.all p v xs) :
    ∃ t b, Pass (steps r p id opt v xs) w a t b ∧
      w.extendsHeap t ∧ Ready r p v id opt t b := by
  induction xs generalizing w a with
  | nil => exact ⟨w,a,skip_iff.mpr ⟨rfl,rfl⟩,w.unchanged,live⟩
  | cons x xs ih =>
    obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨u,l,call⟩ := TemporalMerge.step live one
    obtain ⟨t,b,ran,ex,ready⟩ := ih call.original more
    exact ⟨t,b,seq_iff.mpr ⟨u,l,step_iff.mpr call,ran⟩,World.append call.kept ex,ready⟩

end JsProof.Test262.TemporalMergeComposition
