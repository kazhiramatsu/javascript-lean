import FlowTemporalDurationRejectFailure
import FlowTemporalTypesSamples

/-!
Evaluate the supplied expression before creating the optional overflow
bag. Symbols consume exactly one fresh identity. The shape also covers
the distinct prototypes of array literals and arrow functions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationRejectComposition
open Objects Objects.Temporal TemporalDurationReject
open Values (Text Number)
open TemporalInvalid (Realm Site Fixture Ready Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean Global Fault TypeErrorInfo)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u z m : World S} {r : Realm} {e : TypeErrorInfo}
  {i j fn : ObjectId} {strict : Bool} {f : Fault} {c : TemporalDurationReject.Call}
  {xs ys : Fields} {ks : List Part} {k : Part} {x : V} {v : Option Scalar} {d : Duration}
  {a : Shape} {arg : Argument} {opt : Option Text} {p : TemporalDurationReject.Program}

open TemporalWorld (allocate allocate_iff)
variable {args : List V}

def allocateShape (r : Realm) (fn : ObjectId) (a : Shape) : Code S ObjectId :=
  allocate (build r fn a)

theorem allocate_iff_shape :
    Runs sys (allocateShape r fn a) w j t ↔ Made r fn w a j t := by
  rw [allocateShape,allocate_iff]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨(World.push_state w (build r fn a) none).1,rfl,rfl⟩
  · rintro ⟨_,rfl,rfl⟩; exact ⟨rfl,rfl⟩

theorem shape_frame (h : Made r fn w a j t) : w.extendsHeap t := by
  obtain ⟨_,_,rfl⟩ := h
  exact World.push_preserves _ _ _

def argument (r : Realm) (fn : ObjectId) : Argument → Code S V
  | .basic v => .done (.primitive v)
  | .symbol => TemporalTypesComposition.fresh
  | .fresh a => (allocateShape r fn a).bind fun j => .done (.object j)

theorem argument_iff : Runs sys (argument r fn arg) w x t ↔ Evaluate r fn w arg x t := by
  constructor
  · intro h
    cases arg with
    | basic => rw [argument] at h; cases h; exact .basic
    | symbol =>
      rw [argument,TemporalTypesComposition.fresh,Runs.read_iff,Runs.write_iff] at h
      cases h
      exact .symbol
    | fresh =>
      rw [argument,Runs.bind_iff] at h
      obtain ⟨_,_,made,done⟩ := h
      cases done
      exact .fresh (allocate_iff_shape.mp made)
  · intro h
    cases h with
    | basic => exact .done
    | symbol => exact .read (.write .done)
    | fresh made => exact Runs.bind (allocate_iff_shape.mpr made) .done

def symbolic : Argument → Bool
  | .symbol => true
  | _ => false

theorem argument_frame (h : Evaluate r fn w arg x t) :
    w.extendsHeap t ∧ t.symbol = (if symbolic arg then w.symbol+1 else w.symbol) := by
  cases h with
  | basic | symbol => exact ⟨World.unchanged _,rfl⟩
  | fresh made =>
    refine ⟨shape_frame made,?_⟩
    obtain ⟨_,_,rfl⟩ := made
    rfl

def optionsAt (r : Realm) (x : V) : Option Text → Code S (List V)
  | none => .done [x]
  | some mode => (allocate (options r mode)).bind fun j => .done [x,.object j]

theorem options_iff : Runs sys (optionsAt r x opt) w args t ↔ Arguments r w x opt args t := by
  constructor
  · intro h
    cases opt with
    | none => rw [optionsAt] at h; cases h; exact .one
    | some =>
      rw [optionsAt,Runs.bind_iff] at h
      obtain ⟨_,_,made,done⟩ := h
      obtain ⟨rfl,rfl⟩ := allocate_iff.mp made
      cases done
      exact .two
  · intro h
    cases h with
    | one => exact .done
    | two => exact Runs.bind (allocate_iff.mpr ⟨rfl,rfl⟩) .done

theorem options_frame (h : Arguments r w x opt args t) : w.extendsHeap t ∧ t.symbol = w.symbol := by
  cases h with
  | one => exact ⟨World.unchanged _,rfl⟩
  | two => exact ⟨World.push_preserves _ _ _,rfl⟩

end JsProof.Test262.TemporalDurationRejectComposition
