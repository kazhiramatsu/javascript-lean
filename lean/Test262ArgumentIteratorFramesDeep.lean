import Test262ArgumentIteratorFramesProjection

/-! Use the helper's actual recursive comparison contract. An unsupported projection or incomplete iterator cannot pass. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIteratorFrames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)
open Iteration
open ArgumentIsolation (project nat)

def deep (x y : E) := (HarnessDeep.check false HarnessDeep.initial false x y).isSome

def Deep (x y : E) := ∃ t, HarnessDeep.Observed false HarnessDeep.initial x y false t

theorem deep_checked {x y} (ok : deep x y = true) : Deep x y := by
  unfold deep at ok
  cases h : HarnessDeep.check false HarnessDeep.initial false x y with
  | none => rw [h] at ok;cases ok
  | some t => exact ⟨_,HarnessDeep.observed h⟩

/- The deep helper profile takes one UTF-16 unit per key. The first
unit is injective and order preserving on these two keys. No object
outside the closed iterator result shape is projected this way. -/
theorem pair_shape (proto v b) :
    (IteratorResult.object proto v b).properties =
      [(.string (118 :: [97,108,117,101]),.fresh v),
       (.string (100 :: [111,110,101]),.fresh (flag b))] ∧
    100 < (118 : Nat) := ⟨rfl,by decide⟩

def pair (v : E) (done : Bool) := HarnessDeep.Expr.fields [[118],[100]]
  [v,.literal (.flag done)]

structure Result where
  value : Item
  done : Bool
  deriving Lean.ToExpr

def Result.expr (r : Result) := pair r.value.expr r.done

def result (q : Actuals) (h : Store) (i : ObjectId) : Option E := do
  let v ← Indexed.read h i IteratorResult.valueKey
  let .primitive (.flag done) ← Indexed.read h i IteratorResult.doneKey | none
  return pair (← projection q h v) done

def Revealed (q : Actuals) (h : Store) (i : ObjectId) (e : E) :=
  ∃ v b x, Indexed.read h i IteratorResult.valueKey = some v ∧
    Indexed.read h i IteratorResult.doneKey = some (flag b) ∧
    Projects q h v x ∧ e = pair x b

theorem revealed {q h i e} (ok : result q h i = some e) : Revealed q h i e := by
  unfold result at ok
  obtain ⟨v,a,r⟩ := unpack ok
  obtain ⟨d,b,r⟩ := unpack r
  cases d with
  | primitive d =>
    cases d with
    | flag done =>
      obtain ⟨x,k,r⟩ := unpack r
      cases r
      exact ⟨v,done,x,a,b,projected k,rfl⟩
    | _ => cases r
  | _ => cases r

end JsProof.Test262.ArgumentIteratorFrames
