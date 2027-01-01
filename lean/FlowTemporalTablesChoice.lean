import FlowTemporalTablesLoop

/-!
Fixed source sequences do not perform array allocation. A table marked
as an array executes the real array and length reads instead. These
rules may be nested, with a different input type at each level.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTables
open Objects Objects.Temporal TemporalInfinity
open TemporalWorld (Code Machine Trace trace_iff)
open Flow (Runs)
open GeneratorMeta (V)
variable {S X : Type} {sys : Machine S} {w t : World S} {pos : Nat} {xs ys : List X}
  {r : TemporalInvalid.Realm} {f : X → Code S Unit} {act : TemporalInfinity.Step S X}
  {view : X → V} {isArray : Bool}

theorem inline_iff (ok : Implements f act) :
    Runs sys (Flow.Series.compile f xs) w () t ↔
      Series act (fun _ _ _ => True) w pos xs t := by
  induction xs generalizing w pos with
  | nil => exact ⟨(fun ran => by cases ran; exact .done),fun h => by cases h; exact .done⟩
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,more⟩
      exact .next trivial (ok.mp one) (ih.mp more)
    · intro h
      cases h with | next _ one more => exact ⟨_,ok.mpr one,ih.mpr more⟩

theorem sequence_iff (ok : Implements f act) :
    Runs sys (Flow.Series.compile f xs) w () t ↔ Sequence act xs w t := inline_iff ok

theorem sequence_append : Trace (Flow.Series.compile f (xs ++ ys)) w () t ↔
    ∃ u, Trace (Flow.Series.compile f xs) w () u ∧ Trace (Flow.Series.compile f ys) u () t :=
  Flow.Series.trace_append

def choice (r : TemporalInvalid.Realm) (isArray : Bool) (view : X → V)
    (f : X → Code S Unit) (xs : List X) : Code S Unit :=
  if isArray then each r view f xs else Flow.Series.compile f xs

theorem choice_iff (ok : Implements f act) :
    Runs sys (choice r isArray view f xs) w () t ↔ Loop r isArray view act xs w t := by
  cases isArray
  · exact sequence_iff ok
  · exact each_iff ok

def Preserves (act : TemporalInfinity.Step S X) : Prop :=
  ∀ {x w t}, act x w t → w.extendsHeap t

theorem preserves_series {access : World S → Nat → X → Prop} (ok : Preserves act)
    (h : Series act access w pos xs t) : w.extendsHeap t := by
  induction h with
  | done => exact World.unchanged _
  | next _ one _ ih => exact World.append (ok one) ih

theorem each_preserves (ok : Preserves act)
    (h : ForEach r view act xs w t) : w.extendsHeap t := by
  obtain ⟨_,_,made,_,done⟩ := h
  exact World.append (TemporalTypesComposition.array_keeps made) (preserves_series ok done)

theorem choice_preserves (ok : Preserves act)
    (h : Loop r isArray view act xs w t) : w.extendsHeap t := by
  rw [Loop] at h
  split at h
  · exact each_preserves ok h
  · exact preserves_series ok h

end JsProof.Test262.TemporalTables
