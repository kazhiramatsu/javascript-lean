import FlowTemporalWrapBlock

/-!
Calls in a block share the symbolic bindings, whereas the real heap
changes after each call. Recover the actual amount before continuing.
Reading a loop label and spelling the helper message are obligations
only in the loop form.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrapComposition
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
open TemporalWrap (Block Assertion)
variable {xs ys : List Assertion} {q : Block} {qs rs : List Block}

open TemporalDay (Extension)
open TemporalDistanceComposition (perform perform_exact invoke_iff)
variable {st : Store} {loop : Bool} {x : Assertion}

def invokeAll (strict : Bool) (r : Host) (c : Context) (e : Env)
    (st : Store) (msg : Text) : List Assertion → World S → Calendars → Option (World S × Calendars)
  | [],w,a => some (w,a)
  | x::xs,w,a => do
    let (u,l) ← perform strict r c e (x.call msg) st w a
    invokeAll strict r c e st msg xs u l

theorem invoke_exact (strict : Bool) (live : TemporalDistance.Live r c.p w)
    (ready : TemporalMove.State r.prior c st e w a)
    (text : loop = true → TemporalWrap.Reads strict e xs msg)
    (work : TemporalWrap.tests c st xs msg) :
    ∃ t b, invokeAll strict r c e st msg xs w a = some (t,b) ∧
      Pass (calls strict loop r c e msg xs) w a t b ∧ Extension w a t b := by
  unfold TemporalWrap.tests at work
  induction xs generalizing w a with
  | nil =>
    exact ⟨w,a,rfl,skip_iff.mpr ⟨rfl,rfl⟩,TemporalDay.same (World.unchanged _) _⟩
  | cons x xs ih =>
    rw [List.all_cons] at work
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp work
    cases eq : TemporalDistance.compute c st (x.call msg) with
    | none => rw [eq] at head;contradiction
    | some d =>
      obtain ⟨u,l,result,ran,ex⟩ := perform_exact strict live ready eq
      have correct := TemporalWrap.exactDuration (invoke_iff.mp ran)
      subst d
      obtain ⟨t,b,finish,rest,last⟩ := ih (live.keep ex.kept) (ready.extend ex)
        (fun yes y mem => text yes y (List.mem_cons_of_mem _ mem)) tail
      refine ⟨t,b,Assign.bind_some_iff.mpr ⟨_,result,finish⟩,?_,ex.trans last⟩
      exact seq_iff.mpr ⟨u,l,single_iff.mpr
        ⟨fun yes => text yes x List.mem_cons_self,invoke_iff.mp ran⟩,rest⟩

end JsProof.Test262.TemporalWrapComposition
