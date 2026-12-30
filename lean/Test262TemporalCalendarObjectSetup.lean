import Test262TemporalCalendarObjectInputs

/-!
Preserve all captured bindings and allocate both comparison arrays in
the current heap before defining the calendar getter on the argument.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarObject
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready)
open TemporalTypes (TypeErrorInfo)
open TemporalPartial (Home)
open Objects.Temporal.CalendarChange (Decision Resolve receives carries convert)
open TemporalRelations (Definition Source)
variable {S : Type} {base w t u v : World S} {r : Realm} {f g : Family} {e : TypeErrorInfo}
  {i j a : ObjectId} {strict : Bool}
open TemporalPartialAccess (EligibleList Eligible Outside Configured Dense values)
open TemporalCalendarChange (Live Copy Resolved)
open TemporalPartial (Constructed)
open TemporalDay (bound Initialized Pending)
open TopLevel (Env)
variable {ids : List ObjectId} {k n : Nat}

variable {ds : List Entry} {env : Env}

theorem create (strict : Bool) (h : Home r e f w)
    (pending : Pending env (keys ds)) (ok : ds.all Entry.test = true) :
    ∃ ids b t, Create strict r env w ds ids b t ∧
      (∀ k y, bound env k y → bound b k y) ∧ b.target = env.target ∧
      ds.length = ids.length ∧ Inputs r w t ids ∧ w.extendsHeap t := by
  induction ds generalizing w env with
  | nil =>
    exact ⟨_,_,_,.nil,fun _ _ h => h,rfl,rfl,
      ⟨⟨.nil,by intro _ hit; cases hit⟩,by intro _ hit; cases hit⟩,World.unchanged _⟩
  | cons d ds ih =>
    rw [List.all_cons,Bool.and_eq_true,Entry.test,Bool.and_eq_true] at ok
    obtain ⟨i,u,made,wu⟩ := TemporalPartial.construct strict h ok.1.2
    obtain ⟨b,init,rest⟩ := TemporalDay.Pending.start (.script strict)
      (k := key d.decl.name) (ks := keys ds) pending (.object i)
    obtain ⟨ids,c,t,tail,stay,target,len,inputs,ut⟩ := ih (h.more wu) rest ok.2
    exact ⟨_,_,_,.more made init tail ((stay _ _ init.now).read _).1,
      fun _ _ keep => stay _ _ (init.keeps keep),target.trans init.target,
      congrArg Nat.succ len,inputs.cons wu ut made ok.1.1,World.append wu ut⟩

/-- Install a getter after two fresh arrays have been allocated. The
    change affects only one already existing node. -/
theorem after (wu : w.extendsHeap u) (event : Outside u i t) : Outside w i t := by
  refine ⟨event.extra.trans wu.1,?_,?_⟩
  · intro k o seen ne
    exact event.node _ _ (wu.2 _ _ seen).1 ne
  intro k o seen
  obtain ⟨present,same⟩ := wu.2 _ _ seen
  exact (event.slots _ _ present).trans same

def ObservedEmpty (w : World S) (a : ObjectId) :=
  IntrinsicOwn.Reads w.heap a Assign.lengthKey (.primitive (.number (.ofNat 0)))

theorem blank (r : Realm) (w : World S) (known : Eligible r w i) :
    ∃ a u, TemporalTypes.Literal r w [] a u ∧ w.extendsHeap u ∧
      ∀ v, Outside u i v → ∀ t, v.extendsHeap t → ObservedEmpty t a := by
  let o := Arrays.build (some r.arrayProto) 0 []
  obtain ⟨fresh,node,_,ext⟩ := World.push_state w o none
  obtain ⟨_,_,_,_,_,_,old⟩ := known
  have ne : w.heap.nodes.length ≠ i := by
    intro same
    subst i
    rw [fresh] at old
    cases old
  refine ⟨_,_,⟨o,rfl,rfl,rfl⟩,ext,?_⟩
  intro v frame t vt
  have still := (vt.2 _ _ (frame.node _ _ node ne)).1
  exact IntrinsicOwn.reads (w := true) (e := false) (c := false) still rfl

end JsProof.Test262.TemporalCalendarObject
