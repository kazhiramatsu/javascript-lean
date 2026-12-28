import ObjectArrayFromRules

/-!
Order and abrupt-completion laws for arbitrary heaps. A mapper
or a failed define closes only an acquired iterator. A failing next
does not close, and a failing length assignment occurs after done.
Closing preserves the original throw even when return fails.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace ArrayFrom
open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason)
variable {S : Type}

open Assignment.Closing (Closed returnKey)

variable {ctx : Context} {ops : Ops S} {h t u : Heap S} {p q : Frame}
  {target self i n : Nat} {r : Record} {err : Reason} {v : Value}

theorem invalid_mapper (provided : ctx.mapper ≠ .undef)
    (notCallable : callable ops h ctx.mapper = false) :
    Runs ctx ops h .start ⟨.mapperCheck,.typeError,h⟩ := by
  have no : ¬(ctx.mapper = .undef ∨ callable ops h ctx.mapper = true) := by
    rintro (eq|eq)
    · exact provided eq
    · cases eq.symm.trans notCallable
  apply Runs.next _ Runs.stop
  rw [Step,action,ite_eq_right no]
  exact ⟨rfl,rfl⟩

theorem construct_first (fn : Value)
    (rejected : ops.construct h ctx.constructor none = some (.throwValue v,t)) :
    Runs ctx ops h (.construct self (.inr fn)) ⟨.construct,.throwValue v,t⟩ :=
  .next (q:=.stop .construct (.throwValue v)) ⟨_,rejected,rfl⟩ .stop

theorem iter_args {a} (fn : Value)
    (created : ops.construct h ctx.constructor none = some (.normal a,t)) :
    Step ctx ops h (.construct self (.inr fn)) t (.acquire a self fn) :=
  ⟨_,created,rfl⟩

theorem array_like_args {a} (small : n ≤ ArraySearch.limit)
    (created : ops.construct h ctx.constructor (some n) = some (.normal a,t)) :
    Step ctx ops h (.construct self (.inl n)) t (.advance a (.arrayLike self n) 0) := by
  rw [Step,action,ite_eq_left small]
  exact ⟨_,created,rfl⟩

theorem failed_advance {whereAt} (small : i < ArraySearch.limit)
    (raised : Moved ops.hooks true r h (.failed whereAt err,t)) :
    Runs ctx ops h (.advance target (.iterable r) i)
      ⟨.pull whereAt,err.completion,t⟩ := by
  apply Runs.next _ Runs.stop
  rw [Step,action,ite_eq_left small]
  exact ⟨_,raised,rfl⟩

theorem after_done (small : i < ArraySearch.limit)
    (done : Moved ops.hooks true r h (.exhausted,t)) :
    Step ctx ops h (.advance target (.iterable r) i) t (.finish target i) := by
  rw [Step,action,ite_eq_left small]
  exact ⟨_,done,rfl⟩

theorem mapper_args {path : Route} {y : Value} (provided : ctx.mapper ≠ .undef)
    (called : call ops h ctx.thisArg [v,.primitive (.number (.ofNat i))] ctx.mapper = (.normal y,t)) :
    Step ctx ops h (.map target path i v) t (.define target path i y) := by
  rw [Step,action,ite_eq_right provided]
  exact ⟨_,called,rfl⟩

theorem priority {it : ObjectId} {site : Phase} {result}
    (close : Closed ops.hooks t it err.completion (result,u)) :
    result = err.completion ∧
    Runs ctx ops t (.close it site err) ⟨site,err.completion,u⟩ := by
  have stable : result = err.completion := by
    obtain ⟨_,_,eq⟩ := close
    cases err <;> exact (congrArg Prod.fst eq).symm
  cases stable
  exact ⟨rfl,.next (q:=.stop site _) ⟨_,close,rfl⟩ .stop⟩

theorem closed {it : ObjectId} {site : Phase} {got}
    (read : Get ops.hooks.call t it returnKey (.object it) t.nodes.length got) :
    Runs ctx ops t (.close it site err)
      ⟨site,err.completion,(Assignment.Closing.invoke ops.hooks it got).2⟩ := by
  cases err <;> exact .next (q:=.stop site _) ⟨_,⟨_,read,rfl⟩,rfl⟩ .stop

theorem map_error (provided : ctx.mapper ≠ .undef)
    (bad : call ops h ctx.thisArg [v,.primitive (.number (.ofNat i))] ctx.mapper = (err.completion,t)) :
    Step ctx ops h (.map target (.iterable r) i v) t (.close r.iterator .map err) := by
  rw [Step,action,ite_eq_right provided]
  exact ⟨_,bad,by cases err <;> rfl⟩

theorem define_error
    (bad : ops.define h target i v = some (.typeError,t)) :
    Step ctx ops h (.define target (.iterable r) i v) t (.close r.iterator .define .typeError) :=
  ⟨_,bad,rfl⟩

theorem define_array_like
    (bad : ops.define h target i v = some (.typeError,t)) :
    Runs ctx ops h (.define target (.arrayLike self n) i v) ⟨.define,.typeError,t⟩ :=
  .next (q:=.stop .define .typeError) ⟨_,bad,rfl⟩ .stop

theorem limit (large : ArraySearch.limit ≤ i) :
    Step ctx ops h (.advance target (.iterable r) i) h (.close r.iterator .tooLarge .typeError) := by
  rw [Step,action,ite_eq_right (Nat.not_lt.mpr large)]
  exact ⟨rfl,rfl⟩

theorem final_set (bad : ops.finish h target i = some (.throwValue v,t)) :
    Runs ctx ops h (.finish target i) ⟨.finish,.throwValue v,t⟩ :=
  .next (q:=.stop .finish (.throwValue v)) ⟨_,bad,rfl⟩ .stop

end ArrayFrom

end JsProof.Objects.Iteration
