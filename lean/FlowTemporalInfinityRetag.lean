import FlowTemporalInfinityBoundary

/-!
Lift the freedom of the last callback to a complete nested traversal.
Length and index reads all occur before the last callback returns. For
both comparison and non-comparison batches the last trial is observed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInfinityComposition
open Objects Objects.Temporal TemporalInfinity
open TemporalInvalid (Site Live Ready)
open TemporalTypes (Part Bag)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open NumberHook (Hook Log)
variable {S : Type} {r : TemporalInvalid.Realm} {sym : SymbolId}
  {w t u z y d : World S} {i j b : ObjectId} {k : Part} {v : V}
  {more : List V} {a : Trial} {opt : Option Text} {p : TemporalInfinity.Program}
  {sign : Sign} {strict monitor : Bool}

variable {A : Type} {f : TemporalInfinity.Step S A} {xs : List A}
  {seen : World S → Nat → A → Prop} {pos : Nat} {view : A → V}

def Retags (action : World S → World S → Prop) : Prop :=
  ∀ {w t}, action w t → ∀ n, action w (retag t n)

theorem tail_retag {last : A} (ok : Retags (f last))
    (run : Series f seen w pos (xs ++ [last]) t) (n : Nat) :
    Series f seen w pos (xs ++ [last]) (retag t n) := by
  induction xs generalizing w pos with
  | nil =>
    cases run with
    | next read call after => cases after; exact .next read (ok call n) .done
  | cons x xs ih =>
    cases run with
    | next read call after => exact .next read call (ih after)

theorem batch_retag : Retags (Batch strict r sym p i j sign k opt (S := S)) := by
  intro w t run n
  rw [Batch,Sequence,trials] at run ⊢
  by_cases cmp : p.site.op = .compare
  · rw [ite_eq_left cmp] at run ⊢
    exact tail_retag (xs := [⟨false,false⟩,⟨false,true⟩,⟨true,false⟩])
      (last := ⟨true,true⟩) (f := Attempt strict r sym p i j k sign opt)
      (fun {_ _} h => attempt_retag rfl h) run n
  · rw [ite_eq_right cmp] at run ⊢
    exact tail_retag (xs := [⟨false,false⟩]) (last := ⟨true,false⟩)
      (f := Attempt strict r sym p i j k sign opt) (fun {_ _} h => attempt_retag rfl h) run n

theorem series_retag (all : ∀ a, Retags (f a)) (ne : xs.isEmpty = false)
    (run : Series f seen w pos xs t) (n : Nat) : Series f seen w pos xs (retag t n) := by
  induction run with
  | done => cases ne
  | @next start mid stop pos x xs read call tail ih =>
    cases xs with
    | nil => cases tail; exact .next read (all x call n) .done
    | cons => exact .next read call (ih rfl)

theorem each_retag (all : ∀ a, Retags (f a)) (ne : xs.isEmpty = false) :
    Retags (ForEach r view f xs) := by
  rintro _ _ ⟨id,u,literal,len,body⟩ n
  exact ⟨id,u,literal,len,series_retag all ne body n⟩

theorem loop_retag {onArray : Bool} (all : ∀ a, Retags (f a)) (ne : xs.isEmpty = false) :
    Retags (Loop r onArray view f xs) := by
  cases onArray with
  | true => exact each_retag all ne
  | false => exact fun {_ _} ran => series_retag all ne ran

end JsProof.Test262.TemporalInfinityComposition
