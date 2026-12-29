import Test262TemporalRejectLoopRead

/-!
Carry the current index and the next heap through each series of caught
exceptions. Every advance checks length again. At the terminating read
the cursor must be exactly the original length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalRejectLoop
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Site Row Fixture Attempt Shared Live)
open GeneratorMeta (ascii key V)

open TemporalInvalid (Unpack Assertions Loaded Dense rowOK Initialize)
open IntrinsicOwn (Reads)

def Length (w : World S) (a n : Nat) :=
  Reads w.heap a Assign.lengthKey (.primitive (.number (.ofNat n)))

inductive Walk (strict : Bool) (r : Realm) (p : Program) (i a : ObjectId) :
    World S → Nat → List Row → World S → Prop where
  | done {w} : Length w a p.rows.length → Walk strict r p i a w p.rows.length [] w
  | next {w u t index row rest v} :
      Length w a p.rows.length → index < p.rows.length →
      Reads w.heap a (Assign.indexKey index) v → Unpack w row v → row.shape = some true →
      Assertions strict r p.site i row.arg w p.attempts u →
      Walk strict r p i a u (index+1) rest t →
      Walk strict r p i a w index (row::rest) t

variable {S : Type} {r : Realm} {p : Program} {w : World S} {i a n : Nat} {xs : List Row}

theorem visit (strict : Bool) (live : Live r p.site w) (shared : Shared r w p.site p.binding i)
    (goal : p.site.goal.isSome = true)
    (calls : p.attempts.all (Attempt.admitted p.site p.binding) = true)
    (loaded : ∀ u, w.extendsHeap u → Length u a p.rows.length ∧ Loaded u a n xs)
    (size : n + xs.length = p.rows.length) (rows : xs.all (rowOK p.site true) = true) :
    ∃ t, Walk strict r p i a w n xs t ∧ w.extendsHeap t := by
  induction xs generalizing w n with
  | nil =>
    have stop : n = p.rows.length := size
    rw [stop]
    exact ⟨_,.done (loaded w (World.unchanged _)).1,World.unchanged _⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,rowOK,Bool.and_eq_true,decide_eq_true_eq] at rows
    have lt : n < p.rows.length := by
      rw [← size,List.length_cons,Nat.add_succ]
      exact Nat.succ_le_succ (Nat.le_add_right _ _)
    obtain ⟨mid,one,e⟩ := TemporalInvalid.assertions strict goal live shared
      (TemporalInvalid.denied rows.1.2) calls
    have tail : ∀ u, mid.extendsHeap u → Length u a p.rows.length ∧ Loaded u a (n+1) xs := by
      intro u later
      obtain ⟨length,all⟩ := loaded _ (World.append e later)
      cases all with
      | cons _ _ rest => exact ⟨length,rest⟩
    have next : n + 1 + xs.length = p.rows.length := by
      rw [Nat.add_right_comm]; exact size
    obtain ⟨t,more,kept⟩ := ih (live.preserved e) (shared.preserved e) tail next rows.2
    obtain ⟨length,all⟩ := loaded w (World.unchanged w)
    cases all with
    | cons hit value _ =>
      exact ⟨_,.next length lt hit value rows.1.1 one more,World.append e kept⟩

def Executed (strict : Bool) (p : Program) (r : Realm) (w : World S) :=
  ∃ i a u t, Initialize r w p i a u ∧ Walk strict r p i a u 0 p.rows t ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  p.site.target.Listed ∧ p.site.goal.isSome = true ∧ p.pairs = true ∧
    p.rows.isEmpty = false ∧ p.attempts.isEmpty = false ∧
    ∀ (S : Type) (r : Realm) (w : World S), Live r p.site w → Executed strict p r w

theorem verified (pairs : p.pairs = true) (ok : check p = true) (strict : Bool) :
    Verified strict p := by
  simp only [check,TemporalInvalid.check,pairs,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨listed,goal⟩,binding⟩,bound⟩,nonempty⟩,called⟩,calls⟩,rows⟩ := ok
  refine ⟨TemporalBuiltin.listed listed,goal,pairs,nonempty,called,?_⟩
  intro S r w live
  obtain ⟨i,a,u,init,shared,dense,pres⟩ := TemporalInvalid.initializeWorld (p := p) r w binding bound
  obtain ⟨t,run,kept⟩ := visit (p := p) (a := a) (n := 0) strict (live.preserved pres)
    shared goal calls dense (Nat.zero_add _) rows
  exact ⟨i,a,u,t,init,run,World.append pres kept⟩

theorem realized {strict : Bool} (h : Verified strict p) :
    ∃ r, ∃ w : World Unit, Live r p.site w ∧ Executed strict p r w :=
  ⟨_,_,TemporalInvalid.Example.live _,h.2.2.2.2.2 _ _ _ (TemporalInvalid.Example.live _)⟩

end JsProof.Test262.TemporalRejectLoop
