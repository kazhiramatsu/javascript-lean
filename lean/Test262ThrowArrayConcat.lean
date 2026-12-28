import Test262ThrowArrayOperand

/-!
For a method call, the intrinsic is looked up on the receiver before the argument expression is evaluated. The shared concat semantics then selects species, copies the two operands and sets the result length. A failed request or insufficient work budget cannot yield a caught value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThrowArray
open JsProof.Objects (ObjectId)
open ConcatScripts (Realm ops slot key)
open GeneratorMeta (unpack repack)

inductive Expression where
  | direct (a : Arg)
  | concat (a : Arg)
  deriving Lean.ToExpr

def lookup (n : Names) (h : Realm) : Option Realm := do
  let (v,t) ← RangeScripts.load h n.left key
  guard (v = .object slot)
  pure t

theorem lookup_iff {n h t} :
    lookup n h = some t ↔ RangeScripts.load h n.left key = some (.object slot,t) := by
  constructor
  · intro ok
    obtain ⟨⟨v,u⟩,read,ok⟩ := unpack ok
    obtain ⟨_,guarded,ok⟩ := unpack ok
    cases ok
    unfold guard at guarded
    split at guarded
    · rename_i eq
      rw [eq] at read
      exact read
    · cases guarded
  · intro hit
    refine repack hit (repack (x := ()) ?_ rfl)
    unfold guard;rw [ite_eq_left rfl];rfl

def combine (i j : ObjectId) (h : Realm) : Option (ObjectId × Realm) := do
  let (.normal (.object target),t) ← Objects.ArrayConcat.request ops h (.object i)
    [.object j] 6 | none
  pure (target,t)

def Combined (i j : ObjectId) (h : Realm) (target : ObjectId) (t : Realm) : Prop :=
  ∃ work, Objects.ArrayConcat.Executes ops h (.object i) [.object j]
    (.normal (.object target),t) work ∧ work ≤ 6

theorem combine_iff {i j h target t} :
    combine i j h = some (target,t) ↔ Combined i j h target t := by
  unfold Combined
  rw [← Objects.ArrayConcat.invoke_iff,← Objects.ArrayConcat.normal_request_iff]
  constructor
  · intro ok
    obtain ⟨⟨status,w⟩,ran,ok⟩ := unpack ok
    cases status with
    | normal v =>
      cases v with
      | object => cases ok;exact ran
      | _ => cases ok
    | _ => cases ok
  · intro ok
    exact repack ok rfl

inductive Evaluated (n : Names) (h : Realm) : Expression → ObjectId → Realm → Prop
  | plain : Arg.Ready n h a i t → Evaluated n h (.direct a) i t
  | joined : RangeScripts.load h n.left key = some (.object slot,u) →
      Arg.Ready n u a j v → Combined n.left j v i t → Evaluated n h (.concat a) i t

def eval (n : Names) (h : Realm) : Expression → Option (ObjectId × Realm)
  | .direct a => a.eval n h
  | .concat a => do
    let u ← lookup n h
    let (j,v) ← a.eval n u
    combine n.left j v

theorem eval_iff {n h expr i t} : eval n h expr = some (i,t) ↔ Evaluated n h expr i t := by
  constructor
  · cases expr with
    | direct => intro ok;exact .plain (arg_iff.mp ok)
    | concat =>
      intro ok
      rw [eval] at ok
      obtain ⟨u,look,ok⟩ := unpack ok
      obtain ⟨⟨_,_⟩,arg,joined⟩ := unpack ok
      exact .joined (lookup_iff.mp look) (arg_iff.mp arg) (combine_iff.mp joined)
  · intro ok
    cases ok with
    | plain ready => exact arg_iff.mpr ready
    | joined look ready joined =>
      rw [eval]
      exact repack (lookup_iff.mpr look) (repack (arg_iff.mpr ready) (combine_iff.mpr joined))

theorem Evaluated.method {n h i t a} (ok : Evaluated n h (.concat a) i t) :
    ∃ u j v, Objects.Get SearchEffects.total h n.left key (.object n.left)
      h.nodes.length (.normal (.object slot),u) ∧ Arg.Ready n u a j v ∧ Combined n.left j v i t := by
  cases ok with
  | joined found ready mixed =>
    exact ⟨_,_,_,RangeScripts.loading found,ready,mixed⟩

end JsProof.Test262.ThrowArray
