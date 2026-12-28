import Test262CallCaptureWorld

/-!
An escaped probe resolves its captured binding after the caller returned. The original global probe has a different identity and keeps its original scope through the inner invocation. These results quantify over all initial and stored UTF-16 lists.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallCapture
open Values (Text)
open GeneratorMeta (V key ascii num unpack repack)
open Objects.Compound
open AsyncFromSync (take textToken)
open FunctionNew.Read (Reader)
open EvalCells (Scope Store root top readValue read_iff_value)

set_option maxHeartbeats 1200000

theorem bodyProbe (strict named : Bool) (outer : Text) (d : Declaration) :
    let t := run strict named outer d
    t.enclosed.Invoked t.store d.value := by
  dsimp only
  apply Closure.invoked.mpr
  cases d with
  | lexical x => cases strict <;> cases named <;>
      exact ⟨rfl,read_iff_value.mpr ⟨_,Env.resolve_iff.mp rfl,rfl⟩⟩
  | «variable» x => cases x <;> cases strict <;> cases named <;>
      exact ⟨rfl,read_iff_value.mpr ⟨_,Env.resolve_iff.mp rfl,rfl⟩⟩

theorem globalProbe (strict : Bool) (outer : Text) (d : Declaration) :
    let t := run strict true outer d
    ∃ c, t.original = some c ∧ c.Invoked t.store (text outer) ∧
      c.id ≠ t.enclosed.id ∧ c.capture = top := by
  dsimp only
  refine ⟨_,rfl,Closure.invoked.mpr ⟨?_,?_⟩,?_,rfl⟩
  · cases d with
    | lexical s => rfl
    | «variable» s => cases s <;> rfl
  · cases d with
    | lexical x => cases strict <;> exact read_iff_value.mpr ⟨_,Env.resolve_iff.mp rfl,rfl⟩
    | «variable» x => cases x <;> cases strict <;> exact read_iff_value.mpr ⟨_,Env.resolve_iff.mp rfl,rfl⟩
  · cases d with
    | lexical x => exact Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self _))
    | «variable» x => cases x <;> exact Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self _))

theorem laterGlobal (strict : Bool) (outer : Text) (d : Declaration) :
    let s := (run strict false outer d).store
    readValue s top root "x" = some (text outer) := by
  cases d with
  | lexical x => cases strict <;> exact read_iff_value.mpr ⟨_,Env.resolve_iff.mp rfl,rfl⟩
  | «variable» x => cases x <;> cases strict <;> exact read_iff_value.mpr ⟨_,Env.resolve_iff.mp rfl,rfl⟩

theorem installed (strict named : Bool) (outer : Text) (d : Declaration) :
    let t := run strict named outer d
    t.store.script.globals.own (key (destination named d)) =
      some (.data (.object t.enclosed.id) true true false) ∧
    t.enclosed.origin = .frame (owner strict d) ∧
    t.enclosed.capture = activation strict 1 (extent named) := by
  cases d with
  | lexical x => cases named <;> exact ⟨rfl,rfl,rfl⟩
  | «variable» x => cases x <;> cases named <;> exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.CallCapture
