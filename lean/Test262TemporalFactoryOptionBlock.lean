import Test262TemporalFactoryOptionArray

/-!
Allocate all elements of a literal before starting its callbacks.
A separate declaration after the loop is evaluated in the final heap.
The singular case has no array allocation or enumeration.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFactoryOption
open Objects Objects.Temporal Objects.Temporal.CoerceOption
open TemporalInvalid (Realm Site Ready Live Fixture)
open Objects.Temporal.Options (Field ascii)
open TemporalOverflow (Item Held Made Backed factoryOK)
open TemporalTypes (Global TypeErrorInfo)
open TemporalStringOption (Expected Clear V)
open Values (Text Number)

variable {S : Type} {w t u z : World S} {r : Realm} {e : TypeErrorInfo}
  {f : Family} {q : Trial} {x : Item} {s : Sample} {y : V} {v : Payload} {strict : Bool}
variable {b : Block} {p : Program}

inductive Applied (strict : Bool) (r : Realm) (e : TypeErrorInfo) (f : Family) :
    Block → World S → World S → Prop where
  | single {q x w y u t : _} :
      Made r w x y u → Run strict r e f q x y u t →
      Applied strict r e f ⟨.one x,q⟩ w t
  | group {xs ys q w u a z t : _} :
      TemporalOverflow.Evaluate r w xs ys u → TemporalTypes.Literal r u ys a z →
      IntrinsicOwn.Reads z.heap a Assign.lengthKey (.primitive (.number (.ofNat xs.length))) →
      ForEach strict r e f q a xs.length z 0 xs t →
      Applied strict r e f ⟨.group xs,q⟩ w t

theorem applyBlock (strict : Bool) (ctx : Context r e f w) (h : ValidBlock f b) :
    ∃ t, Applied strict r e f b w t ∧ w.extendsHeap t := by
  obtain ⟨inputs,q⟩ := b
  obtain ⟨valid,range,checks⟩ := h
  cases inputs with
  | one x =>
    have ok : test f q x = true := (Bool.and_eq_true_iff.mp checks).1
    obtain ⟨_,result⟩ := checked ok
    obtain ⟨y,u,made,held,wu⟩ := TemporalOverflow.make r w result.supported
    obtain ⟨t,body,ut⟩ := run strict (ctx.later wu) held valid ok
    exact ⟨_,.single made body,World.append wu ut⟩
  | group xs =>
    have ok : xs.all (test f q) = true := checks
    obtain ⟨ys,u,made,held,size,wu⟩ := TemporalOverflow.evaluate r w (supported ok)
    have small : ys.length ≤ Arrays.maxLength := by rw [size]; exact range.2
    obtain ⟨a,z,literal,ready,uz⟩ := TemporalTypes.literal r u small
    have arr := dense literal small
    have length := (ready.2 _ (World.unchanged _)).1
    rw [size] at arr length
    have wz := World.append wu uz
    obtain ⟨t,body,zt⟩ := visit strict (ctx.later wz) valid arr (held.later uz) ok
    exact ⟨_,.group made literal length body,World.append wz zt⟩

inductive Tail (strict : Bool) (r : Realm) (e : TypeErrorInfo) (f : Family) :
    Option Block → World S → World S → Prop where
  | done {w : World S} : Tail strict r e f none w w
  | block {b w t : _} : Applied strict r e f b w t → Tail strict r e f (some b) w t

def Executed (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program)
    (w t : World S) : Prop :=
  ∃ u, Applied strict r e p.family p.first w u ∧ Tail strict r e p.family p.next u t ∧
    w.extendsHeap t

theorem execute (strict : Bool) (ctx : Context r e p.family w) (h : ValidProgram p) :
    ∃ t, Executed strict r e p w t := by
  obtain ⟨u,initial,wu⟩ := applyBlock strict ctx h.first
  cases next : p.next with
  | none => exact ⟨u,u,initial,next.symm ▸ Tail.done,wu⟩
  | some b =>
    obtain ⟨t,second,ut⟩ := applyBlock strict (ctx.later wu) (h.later b next)
    exact ⟨t,u,initial,next.symm ▸ Tail.block second,World.append wu ut⟩

end JsProof.Test262.TemporalFactoryOption
