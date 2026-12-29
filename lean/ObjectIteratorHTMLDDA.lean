import ObjectHTMLDDA
import ObjectIteratorLazy
import ObjectIteratorEager

/-! Fuse a normal predicate return with its immediately following
ToBoolean. Only the four predicate consumers are eligible for this
rewrite. In particular, the iterator result still holds the source
value and its original identity. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.HTMLDDA
open Iteration
open Assignment.Closing (Hooks)

def predicate (slot : ObjectId) (x : Value) :=
  Value.primitive (.flag (truth slot x))

theorem predicate_truth (slot x) : Properties.truthy (predicate slot x) = truth slot x :=
  rfl

variable {S : Type} {ops : Hooks S} {s fn : ObjectId} {v w : Value}
  {n : Nat} {h t : Heap S}

def Returned (ops : Hooks S) (s fn : ObjectId) (v : Value) (n : Nat)
    (h : Heap S) (w : Value) (t : Heap S) : Prop :=
  ops.call fn .undef [v,Eager.index n] h = (.normal (predicate s w),t)

theorem every (r : Record) (ok : Returned ops s fn v n h w t) :
    Eager.accept ops r ⟨.every fn,n⟩ h v =
      if truth s w then Eager.proceed t (.every fn) n
      else Eager.unwind ops r t (Eager.truth false) := by
  unfold Returned at ok
  simp only [Eager.accept,Eager.callback,ok,Eager.answer,predicate_truth]
  rfl

theorem someTrue (r : Record) (ok : Returned ops s fn v n h w t) :
    Eager.accept ops r ⟨.someTrue fn,n⟩ h v =
      if truth s w then Eager.unwind ops r t (Eager.truth true)
      else Eager.proceed t (.someTrue fn) n := by
  unfold Returned at ok
  simp only [Eager.accept,Eager.callback,ok,Eager.answer,predicate_truth]
  rfl

theorem find (r : Record) (ok : Returned ops s fn v n h w t) :
    Eager.accept ops r ⟨.find fn,n⟩ h v =
      if truth s w then Eager.unwind ops r t (.normal (.value v))
      else Eager.proceed t (.find fn) n := by
  unfold Returned at ok
  simp only [Eager.accept,Eager.callback,ok,Eager.answer,predicate_truth]
  rfl

theorem filter (f : Helper.Closure S) (ok : Returned f.hooks s fn v n h w t) :
    Helper.accept f h ⟨.filter fn,n⟩ v =
      if truth s w then some (Helper.give t ⟨.filter fn,n+1⟩ v)
      else some (Helper.again t ⟨.filter fn,n+1⟩) := by
  unfold Returned Eager.index at ok
  simp only [Helper.accept,Helper.callback,Helper.callUser,ok,pure,predicate_truth]
  rfl

end JsProof.Objects.HTMLDDA
