import FlowTemporalPairMutable

/-!
Split a mutable pattern at a synchronized key/value boundary. The
suffix resumes with the exact post-write environment and the next
index. Close the iterator only after the entire pattern.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPairComposition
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
open TemporalMatrix (Entry)
open TemporalPair (Sample Row Slot)
variable {x y : Sample} {q : Row} {s : Slot} {p : TemporalPair.Program}
  {outer : Env} {tag : Option Civil.System} {week first ym : Bool}
  {n k id : ObjectId} {vs : List V} {ks : List Key}

open TemporalPair
variable {more : List Key} {extra : List V}

theorem gather_append (cut : ks.length = vs.length) :
    Pass (gather strict first r i n e (ks ++ more) (vs ++ extra) g) w a t b ↔
      ∃ f u l, Pass (gather strict first r i n e ks vs f) w a u l ∧
        Pass (gather strict first r i (n+ks.length) f more extra g) u l t b := by
  induction ks generalizing n vs w a e with
  | nil =>
    cases vs
    · rw [List.nil_append,List.nil_append,List.length_nil,Nat.add_zero]
      constructor
      · exact fun h => ⟨e,w,a,check_iff.mpr ⟨rfl,rfl,rfl⟩,h⟩
      · rintro ⟨f,u,l,one,rest⟩
        rw [gather,check_iff] at one
        obtain ⟨rfl,rfl,rfl⟩ := one
        exact rest
    · cases cut
  | cons key ks ih =>
    cases vs with
    | nil => cases cut
    | cons v vs =>
      rw [List.cons_append,List.cons_append,List.length_cons,Nat.add_succ,
        ← Nat.succ_add,gather,seq_iff]
      have size := Nat.succ.inj cut
      constructor
      · rintro ⟨m,h,yes,tail⟩
        cases eq : Locals.write strict first e key v with
        | none => rw [eq] at tail;exact False.elim (abort_iff.mp tail)
        | some g =>
          rw [eq] at tail
          obtain ⟨f,u,l,front,last⟩ := (ih size).mp tail
          refine ⟨f,u,l,seq_iff.mpr ⟨m,h,yes,?_⟩,last⟩
          rw [eq];exact front
      · rintro ⟨f,u,l,steps,rest⟩
        rw [gather,seq_iff] at steps
        obtain ⟨m,h,yes,tail⟩ := steps
        refine ⟨m,h,yes,?_⟩
        cases eq : Locals.write strict first e key v with
        | none => rw [eq] at tail;exact False.elim (abort_iff.mp tail)
        | some _ =>
          rw [eq] at tail
          exact (ih size).mpr ⟨f,u,l,tail,rest⟩

def destructure (strict first : Bool) (r : Host) (i : ObjectId)
    (e : Env) (ks : List Key) (vs : List V) (g : Env) : Plan S :=
  capture fun w _ =>
    seq (start r.prior i)
      (after (gather strict first r i 0 e ks vs g) fun t _ => TemporalMatrix.Closes t w.heap.nodes.length)

theorem destructure_iff :
    Pass (destructure strict first r i e ks vs g) w a t b ↔
    Locals.Pattern strict first r i w e ks vs t g ∧ b = a := by
  rw [destructure,capture_iff,seq_iff]
  constructor
  · rintro ⟨m,l,begin,rest⟩
    obtain ⟨opened,rfl⟩ := start_iff.mp begin
    obtain ⟨steps,closed⟩ := after_iff.mp rest
    obtain ⟨values,eq⟩ := gather_iff.mp steps
    exact ⟨⟨m,opened,values,closed⟩,eq⟩
  · rintro ⟨⟨m,opened,values,closed⟩,eq⟩
    exact ⟨m,_,start_iff.mpr ⟨opened,rfl⟩,after_iff.mpr ⟨gather_iff.mpr ⟨values,eq⟩,closed⟩⟩

end JsProof.Test262.TemporalPairComposition
