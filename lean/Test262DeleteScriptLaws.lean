import Test262DeleteScriptEval

/-!
Deletion rules preserve prior effects, trigger GetValue only where
required and keep short-circuit order. A write joins a saved reference
with the evaluated right-hand side and the final heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DeleteScript
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentVariable (global scope Target ctx)
open Objects.Compound.Property (Expression)
open Objects.Compound.Env (Record)
open CompoundAccess (constant)
open JsProof.Test262.Runtime (Lexeme)

variable {strict : Bool} {h t u : World} {e other : Expr} {v : V} {target : Target}

def Removed (strict : Bool) (e : Expr) (h : World) (v : V) (u : World) : Prop :=
  ∃ ref t b, e.evaluate strict h = some (ref,t) ∧
    Deletion.Applied DeleteOrdinary.hooks strict t ref (.normal b,u) ∧ v = flag b

theorem removed_iff : (Expr.remove e).result strict h = some (v,u) ↔ Removed strict e h v u := by
  rw [Expr.result,Expr.evaluate]
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,step,ok⟩ := unpack ok
    obtain ⟨⟨ref,t⟩,left,step⟩ := unpack step
    obtain ⟨⟨status,last⟩,deleted,done⟩ := unpack step
    cases status <;> cases done
    cases ok
    exact ⟨ref,t,_,left,Deletion.apply_iff.mp deleted,rfl⟩
  · rintro ⟨ref,t,b,ran,deleted,rfl⟩
    rw [ran]
    dsimp only [bind,Option.bind]
    rw [Deletion.apply_iff.mpr deleted];rfl

theorem value_returns_true (ok : e.evaluate strict h = some (.value v,t)) :
    (Expr.remove e).result strict h = some (flag true,t) :=
  removed_iff.mpr ⟨_,_,true,ok,rfl,rfl⟩

theorem call_before_delete (ok : (Expr.remove .call).result strict h = some (v,u)) :
    v = flag true ∧ call strict h = some (.undef,u) ∧
      ∃ ctor t, AssignmentVariable.read strict "foo" h =
        some (.normal (.object ctor),t) ∧ ObjectBox.callable t ctor = true ∧
        DeleteOrdinary.setVar strict t "bIsFooCalled" (flag true) = some u := by
  obtain ⟨ref,t,b,left,deleted,rfl⟩ := removed_iff.mp ok
  rw [Expr.evaluate] at left
  obtain ⟨⟨_,_⟩,ran,done⟩ := unpack left
  cases done
  change (Objects.Completion.normal b,u) = (.normal true,_) at deleted
  cases deleted
  obtain ⟨eq,effect⟩ := call_effect ran
  cases eq
  exact ⟨rfl,ran,effect⟩

theorem skip_right (ok : e.result strict h = some (v,t)) (yes : ObjectBox.truth v = true) :
    (Expr.either e other).result strict h = some (v,t) := by
  obtain ⟨⟨ref,w⟩,left,read⟩ := unpack ok
  change getValue strict w ref = some (v,t) at read
  rw [Expr.result,Expr.evaluate,left]
  dsimp only [bind,Option.bind]
  rw [read]
  dsimp only [bind,Option.bind]
  rw [yes];rfl

theorem take_right (ok : e.result strict h = some (v,t)) (no : ObjectBox.truth v = false)
    {y : V} (right : other.result strict t = some (y,u)) :
    (Expr.either e other).result strict h = some (y,u) := by
  obtain ⟨⟨ref,w⟩,left,read⟩ := unpack ok
  obtain ⟨⟨next,z⟩,second,get⟩ := unpack right
  change getValue strict w ref = some (v,t) at read
  rw [Expr.result,Expr.evaluate,left]
  dsimp only [bind,Option.bind]
  rw [read]
  dsimp only [bind,Option.bind]
  rw [no]
  simp only [Bool.false_eq_true,ite_false]
  rw [second]
  dsimp only [bind,Option.bind]
  change getValue strict z next = some (y,u) at get
  rw [get];rfl

def write (strict : Bool) (target : Target) (e : Expr) (h : World) : Option World := do
  let (.normal _,u) ← target.assign strict (e.rhs strict) h | none
  return u

def Written (strict : Bool) (target : Target) (e : Expr) (h u : World) : Prop :=
  ∃ v t w, AssignmentVariable.Link strict target h t w v u ∧ e.result strict t = some (v,w)

theorem written_iff : write strict target e h = some u ↔ Written strict target e h u := by
  unfold write
  constructor
  · intro ok
    obtain ⟨⟨status,_⟩,ran,ok⟩ := unpack ok
    cases status <;> cases ok
    obtain ⟨t,w,link,read⟩ := AssignmentVariable.link_iff.mp ran
    obtain ⟨⟨_,_⟩,rhs,done⟩ := unpack read
    cases done
    exact ⟨_,t,w,link,rhs⟩
  · rintro ⟨v,t,w,link,rhs⟩
    have value : e.rhs strict t = some (.normal v,w) := repack rhs rfl
    exact repack (AssignmentVariable.link_iff.mpr ⟨_,_,link,value⟩) rfl
end JsProof.Test262.DeleteScript
