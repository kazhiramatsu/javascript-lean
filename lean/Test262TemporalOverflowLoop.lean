import Test262TemporalOverflowInvoke

/-!
The same options array is traversed for each input. Index and length
reads use the actual arrays after all earlier calls in both loops,
including their allocations and caught exceptions.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOverflow
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalTypes (Part Stored Clean)
open TemporalConstruct (Input)
open TemporalTypes (Bag Access)
open TemporalDefault (Amount Slot Allocated)
open Values (Number Text)

variable {S : Type} {r : Realm} {w u v t : World S} {i j : ObjectId} {s : Site} {x : Text}

variable {strict : Bool} {arg : Operand} {a b m n : Nat} {xs : List Text}
  {f : Family} {ys : List Objects.Value} {items : List Item}

def Loop (strict : Bool) (r : Realm) (s : Site) (i : ObjectId)
    (arg : Operand) (a : Nat) (xs : List Text) (w t : World S) :=
  TemporalOffset.Walk (Invoke strict r s i arg) a xs.length w 0 xs t

theorem loop (strict : Bool) (ctx : Context r s w i arg)
    (array : TemporalOffset.Available w a xs.length 0 xs) (bad : xs.all rejected = true) :
    ∃ t, Loop strict r s i arg a xs w t ∧ w.extendsHeap t :=
  TemporalOffset.walk _ _ array (fun _ _ later => invoke strict (ctx.later later)) bad

theorem keepOptions (h : TemporalOffset.Available w a n m xs) (ext : w.extendsHeap t) :
    TemporalOffset.Available t a n m xs :=
  ⟨h.1,fun _ later => h.2 _ (World.append ext later)⟩

def nested (strict : Bool) (r : Realm) (f : Family) (a : Nat) (xs : List Text)
    (y : Objects.Value) (w t : World S) :=
  ∃ e, Held r w e y ∧ factoryOK f e = true ∧
    Loop strict r ⟨f,.fromString⟩ r.ctor (.fixed e y) a xs w t

theorem nest (strict : Bool) (env : Env r ⟨f,.fromString⟩ w)
    (inputs : TemporalTypes.Available w b n m ys)
    (held : Backed r w items ys) (ok : items.all (factoryOK f) = true)
    (array : TemporalOffset.Available w a xs.length 0 xs) (bad : xs.all rejected = true) :
    ∃ t, TemporalTypes.Walk (nested strict r f a xs) b n w m ys t ∧ w.extendsHeap t := by
  induction items generalizing w m ys with
  | nil =>
    cases held
    have last : m = n := inputs.1
    rw [last]
    exact ⟨_,.done (inputs.2 _ (World.unchanged _)).1,World.unchanged _⟩
  | cons e rest ih =>
    cases held with
    | @cons _ y _ tail hy more =>
      rw [List.all_cons,Bool.and_eq_true] at ok
      have ctx : Context r ⟨f,.fromString⟩ w r.ctor (.fixed e y) :=
        ⟨env,(by intro nope; cases nope),hy,ok.1⟩
      obtain ⟨len,slot⟩ := inputs.2 w (World.unchanged _)
      obtain ⟨u,body,wu⟩ := loop strict ctx array bad
      have lt : m < n := by
        rw [← inputs.1,List.length_cons,Nat.add_succ]
        exact Nat.succ_le_succ (Nat.le_add_right _ _)
      have visit : nested strict r f a xs y w u := ⟨_,hy,ok.1,body⟩
      obtain ⟨_,later,ut⟩ := ih (env.later wu) (inputs.next wu) (more.later wu) ok.2
        (keepOptions array wu)
      exact ⟨_,.more len lt (slot 0 y rfl) visit later,World.append wu ut⟩

end JsProof.Test262.TemporalOverflow
