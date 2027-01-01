import FlowTemporalPrecisionInitialize
import FlowTemporalTypesStop
import Test262TemporalStringOption

/-!
Compile the literal callback argument before entering the callback.
The observer gets two distinct functions followed by its object.
A Symbol consumes a name but does not allocate a heap node.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOptionComposition
open Objects Objects.Temporal Objects.Temporal.CoerceOption TemporalStringOption
open Objects.Temporal.Options (Step Field ascii)
open TemporalInvalid (Realm Live)
open TemporalTypes (TypeErrorInfo Global)
open TemporalRound (Held Created Converted Point)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff allocate allocate_iff)
open TemporalInvalidComposition (test_step)
open Values (Text)
open Rounding (Mode)
variable {p : TemporalStringOption.Program} {a b : Point} {out : TemporalStringOption.Output}
  {arg : Option Point} {m : Mode} {u : Text} {args actual : List V} {x : V}
  {S : Type} {sys : Machine S} {r : Realm} {e : TypeErrorInfo} {i j : ObjectId}
  {w t v z y : World S} {strict : Bool} {s : Sample} {f : Family}

def sample (r : Realm) : Sample → Code S V
  | .null => .done (.primitive .null)
  | .yes => .done (.primitive (.flag true))
  | .no => .done (.primitive (.flag false))
  | .symbol => .read fun w => .write {w with symbol := w.symbol+1} (.done (.symbol w.symbol))
  | .number => .done (.primitive (.number (.ofNat 2)))
  | .big => .done (.primitive (.big 2))
  | .plain => (allocate {prototype := some r.objectProto}).bind fun k => .done (.object k)
  | .observer => (allocate {}).bind fun i => (allocate {}).bind fun j =>
    (allocate (observedBox r i j)).bind fun k => .done (.object k)

theorem sample_iff : Flow.Runs sys (sample r s) w x t ↔ Supplied r w s x t := by
  constructor
  · intro run
    cases s with
    | null => cases run; exact .null
    | yes => cases run; exact .yes
    | no => cases run; exact .no
    | number => cases run; exact .number
    | big => cases run; exact .big
    | symbol =>
      cases Flow.Runs.write_iff.mp (Flow.Runs.read_iff.mp run)
      exact .symbol
    | plain =>
      obtain ⟨_,_,made,done⟩ := Flow.Runs.bind_iff.mp run
      obtain ⟨rfl,rfl⟩ := allocate_iff.mp made
      cases done
      exact .plain rfl
    | observer =>
      obtain ⟨_,_,one,tail⟩ := Flow.Runs.bind_iff.mp run
      obtain ⟨rfl,rfl⟩ := allocate_iff.mp one
      obtain ⟨_,_,two,tail⟩ := Flow.Runs.bind_iff.mp tail
      obtain ⟨rfl,rfl⟩ := allocate_iff.mp two
      obtain ⟨_,_,three,done⟩ := Flow.Runs.bind_iff.mp tail
      obtain ⟨rfl,rfl⟩ := allocate_iff.mp three
      cases done
      have ij := Heap.node_lt (World.push_state w {} none).2.1
      have jk := Heap.node_lt (World.push_state (w.push {} none) {} none).2.1
      exact .observer rfl rfl rfl rfl rfl rfl (Nat.ne_of_lt ij)
        (Nat.ne_of_lt (Nat.lt_trans ij jk)) (Nat.ne_of_lt jk)
  · intro h
    cases h with
    | null | yes | no | number | big => exact .done
    | symbol => exact .read (.write .done)
    | plain eq =>
      cases eq
      exact Flow.Runs.bind_iff.mpr ⟨_,_,allocate_iff.mpr ⟨rfl,rfl⟩,.done⟩
    | observer a b c d e f _ _ _ =>
      subst_vars
      exact Flow.Runs.bind_iff.mpr ⟨_,_,allocate_iff.mpr ⟨rfl,rfl⟩,
        Flow.Runs.bind_iff.mpr ⟨_,_,allocate_iff.mpr ⟨rfl,rfl⟩,
          Flow.Runs.bind_iff.mpr ⟨_,_,allocate_iff.mpr ⟨rfl,rfl⟩,.done⟩⟩⟩

theorem sample_frame (ok : Supplied r w s x t) : w.extendsHeap t ∧
    t.symbol = (if s = .symbol then w.symbol+1 else w.symbol) := by
  cases ok with
  | null | yes | no | number | big => exact ⟨World.unchanged _,rfl⟩
  | symbol => exact ⟨⟨rfl,fun _ _ node => ⟨node,rfl⟩⟩,rfl⟩
  | plain => exact ⟨World.push_preserves _ _ _,rfl⟩
  | observer _ _ _ _ _ _ _ _ _ =>
    subst_vars
    exact ⟨World.append (World.push_preserves _ _ _)
      (World.append (World.push_preserves _ _ _) (World.push_preserves _ _ _)),rfl⟩

end JsProof.Test262.TemporalStringOptionComposition
