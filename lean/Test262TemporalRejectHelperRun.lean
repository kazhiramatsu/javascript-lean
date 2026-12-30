import Test262TemporalRejectHelperCall

/-!
Each helper string reaches two separately allocated options objects.
Their failure phase agrees, their execution worlds follow one another,
and a new next call observes the same stable array after both errors.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRejectHelper
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Fixture Row Attempt Live Ready Caught Shared Loaded)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word arrow family string)
open TemporalRejectStrings (Bound)
open TemporalInvalid (Unpack)

variable {S : Type} {r : Realm} {w : World S} {a n : Nat} {xs : List Row}

inductive Walk (strict : Bool) (r : Realm) (a : ObjectId) :
    World S → Nat → List Row → World S → Prop where
  | done {start j} : Bound start a (elements false).length → j = (elements false).length →
      Walk strict r a start j [] start
  | step {start mid out j arg rest k final} :
      Bound start a (elements false).length → j < (elements false).length →
      Reads start.heap a (indexKey j) (TemporalInvalid.text arg) →
      Call strict r arg k (ascii "reject") start mid →
      Call strict r arg k (ascii "constrain") mid out →
      Walk strict r a out (j+1) rest final →
      Walk strict r a start j (.single arg::rest) final

theorem visit (strict : Bool) (live : Live r yearSite w)
    (stable : ∀ u, w.extendsHeap u → Bound u a (elements false).length ∧ Loaded u a n xs)
    (count : n + xs.length = (elements false).length) (ok : xs.all factoryRow = true) :
    ∃ t, Walk strict r a w n xs t ∧ w.extendsHeap t := by
  have base := stable _ (World.unchanged _)
  induction xs generalizing w n with
  | nil => exact ⟨_,.done base.1 count,World.unchanged _⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases x with
    | pair | triple => exact False.elim (Bool.false_ne_true ok.1)
    | single arg =>
      have found := ok.1
      have witness : ∃ k, phase arg = some k := by
        rw [factoryRow] at found
        cases eq : phase arg with
        | none => rw [eq] at found; cases found
        | some k => exact ⟨k,rfl⟩
      obtain ⟨k,hit⟩ := witness
      obtain ⟨u,first,kept⟩ := call strict (ascii "reject") live hit
      obtain ⟨v,second,more⟩ := call strict (ascii "constrain") (live.preserved kept) hit
      have both := World.append kept more
      have later : ∀ t, v.extendsHeap t → Bound t a (elements false).length ∧ Loaded t a (n+1) xs := by
        intro t ext
        obtain ⟨fixed,loaded⟩ := stable t (World.append both ext)
        cases loaded with
        | cons _ _ tail => exact ⟨fixed,tail⟩
      rw [List.length_cons,Nat.add_succ,← Nat.succ_add] at count
      obtain ⟨t,rest,pres⟩ := ih (live.preserved both) later count ok.2 (later _ (World.unchanged _))
      have lt := Nat.lt_of_succ_le (Nat.le.intro count)
      cases base.2 with
      | cons access value _ =>
        cases value
        exact ⟨_,.step base.1 lt access first second rest,World.append both pres⟩

def Executed (strict : Bool) (r : Realm) (w : World S) : Prop :=
  ∃ a u t, TemporalInvalid.Built r w (elements false) a u ∧
    Walk strict r a u 0 (elements false) t ∧ w.extendsHeap t

theorem executed (strict : Bool) (live : Live r yearSite w)
    (ok : (elements false).all factoryRow = true) : Executed strict r w := by
  have small : (elements false).length ≤ Arrays.maxLength := by decide
  obtain ⟨a,u,built,dense,pres⟩ := TemporalInvalid.build r w small
  obtain ⟨t,run,kept⟩ := visit (a := a) (n := 0) strict (live.preserved pres) dense (Nat.zero_add _) ok
  exact ⟨_,_,_,built,run,World.append pres kept⟩

end JsProof.Test262.TemporalRejectHelper
