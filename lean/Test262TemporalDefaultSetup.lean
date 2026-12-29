import Test262TemporalDefaultCompute

/-!
Evaluation of the receiver and argument declarations in order.
A missing declaration allocates nothing. Distinct allocations cannot
replace one another, and each branded binding retains exactly the
payload produced by its constructor.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDefault
open Objects Objects.Temporal Objects.Temporal.Constrain
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalTypes (Part Stored Clean)
open TemporalConstruct (Input Literal)
open Values (Number Text)

variable {S : Type} {r : Realm} {w t : World S} {m : Option Amount}
  {s : Source} {i j : ObjectId}

def present : Option Amount → Bool
  | some (.instanceOf x) => x.evaluate.isSome
  | _ => true

def Slot (r : Realm) (w : World S) (i : ObjectId) : Option Amount → Prop
  | none => True
  | some (.record xs) => Stored r xs i w
  | some (.instanceOf x) =>
    ∃ v, x.evaluate = some v ∧ w.internal i = some v ∧ Ready r w x.family i

inductive Allocated (r : Realm) (w : World S) : Option Amount → ObjectId → World S → Prop where
  | skip : Allocated r w none r.ctor w
  | record {xs i t} : TemporalTypes.Made r w xs i t → Allocated r w (some (.record xs)) i t
  | make {x i t} : TemporalInvalid.New r w x i t → Allocated r w (some (.instanceOf x)) i t

theorem allocate (r : Realm) (w : World S) (ok : present m = true) :
    ∃ i t, Allocated r w m i t ∧ Slot r t i m ∧ w.extendsHeap t := by
  cases m with
  | none => exact ⟨_,_,.skip,trivial,World.unchanged _⟩
  | some m =>
    cases m with
    | record xs =>
      obtain ⟨_,_,made,stored,later⟩ := TemporalTypes.made r w xs
      exact ⟨_,_,.record made,stored,later⟩
    | instanceOf x =>
      have valid : TemporalInvalid.appropriate x.family x = true :=
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,ok⟩
      obtain ⟨i,t,made,ready,later⟩ := TemporalInvalid.new_value r w valid
      refine ⟨i,t,.make made,?_,later⟩
      obtain ⟨v,got,_,_,state⟩ := made
      exact ⟨v,got,state.2.2.2.1,ready⟩

theorem Slot.later (h : Slot r w i m) (e : w.extendsHeap t) : Slot r t i m := by
  cases m with
  | none => trivial
  | some m =>
    cases m with
    | record xs => exact TemporalTypes.Stored.preserved h e
    | instanceOf x =>
      obtain ⟨v,got,slot,ready⟩ := h
      have later := ready.preserved e
      obtain ⟨_,_,_,_,node⟩ := ready
      exact ⟨v,got,(e.2 _ _ node).2.trans slot,later⟩

theorem Slot.value {x v} (h : Slot r w i (some (.instanceOf x))) (hit : x.evaluate = some v) :
    w.internal i = some v ∧ Ready r w x.family i := by
  obtain ⟨y,got,slot,ready⟩ := h
  cases Option.some.inj (got.symm.trans hit)
  exact ⟨slot,ready⟩

abbrev subject (s : Source) := s.receiver.map Amount.instanceOf

def Initialized (r : Realm) (s : Source) (w : World S) (i j : ObjectId) (t : World S) :=
  ∃ u, Allocated r w (subject s) i u ∧ Allocated r u s.bound j t

structure Env (r : Realm) (s : Source) (w : World S) (i j : ObjectId) : Prop where
  first : Slot r w i (subject s)
  other : Slot r w j s.bound
  clean : Clean r w
  live : Live r s.site w

theorem Env.later (env : Env r s w i j) (e : w.extendsHeap t) : Env r s t i j :=
  ⟨env.first.later e,env.other.later e,env.clean.preserved e,env.live.preserved e⟩

theorem setup (live : Live r s.site w) (clean : Clean r w)
    (a : present (subject s) = true) (b : present s.bound = true) :
    ∃ i j t, Initialized r s w i j t ∧ Env r s t i j ∧ w.extendsHeap t := by
  obtain ⟨_,u,first,one,wu⟩ := allocate r w a
  obtain ⟨_,_,second,two,ut⟩ := allocate r u b
  have wt := World.append wu ut
  exact ⟨_,_,_,⟨_,first,second⟩,
    ⟨one.later ut,two,clean.preserved wt,live.preserved wt⟩,wt⟩

end JsProof.Test262.TemporalDefault
