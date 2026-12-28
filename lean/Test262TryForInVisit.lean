import Test262TryLoopTransition
import ObjectForInWalk

/-!
Visit is a small-step for-in control relation over a fixed object heap and a changing Script store. Ordinary enumeration and body effects interleave. A checked list of keys is only an implementation of this relation. On a noncontinuing completion the visit ends immediately, without looking up the next descriptor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryForIn
open JsProof.Values (Text)
open JsProof.Objects (Heap)
open JsProof.Objects.ForIn (Cursor Step Walk still)
open GeneratorMeta (unpack repack)

variable {S H V : Type}

abbrev Body (S V : Type) := Text → TryFlow.Action S V

structure Result (S V : Type) where
  keys : List Text
  outcome : TryFlow.Outcome S V

def Result.cons (k : Text) (r : Result S V) := {r with keys := k :: r.keys}

def complete (b : Body S V) : List Text → V → S → Option (Result S V)
  | [],v,s => some ⟨[],.normal (some v),s⟩
  | key :: ks,v,s => do
    let (exit,t) ← b key s
    match TryLoop.carry v exit with
    | none => pure ⟨[key],TryLoop.discharge v exit,t⟩
    | some x =>
      let r ← complete b ks x t
      pure (r.cons key)

inductive Visit (h : Heap H) (b : Body S V) :
    Cursor → V → S → Result S V → Prop
  | done : Step h c .done → Visit h b c v s ⟨[],.normal (some v),s⟩
  | skip : Step h c (.skip d) → Visit h b d v s out → Visit h b c v s out
  | exit : Step h c (.emit k d) → b k s = some (e,t) → TryLoop.carry v e = none →
      Visit h b c v s ⟨[k],TryLoop.discharge v e,t⟩
  | more : Step h c (.emit k d) → b k s = some (e,t) → TryLoop.carry v e = some w →
      Visit h b d w t out → Visit h b c v s (out.cons k)

variable {h : Heap H} {b : Body S V} {c : Cursor} {v : V} {s : S} {out : Result S V}
  {xs : List Text}

theorem from_walk {t : Heap H} (full : Walk still h c xs t)
    (ok : complete b xs v s = some out) : Visit h b c v s out := by
  induction full generalizing s v out with
  | done stop => cases ok;exact .done stop
  | skip skip _ ih => exact .skip skip (ih ok)
  | emit emit noop _ ih =>
    cases noop
    rw [complete] at ok
    obtain ⟨⟨e,t⟩,one,ok⟩ := unpack ok
    dsimp only at ok
    cases eq : TryLoop.carry v e with
    | none => rw [eq] at ok;cases ok;exact .exit emit one eq
    | some w =>
      rw [eq] at ok
      obtain ⟨_,ran,ok⟩ := unpack ok
      cases ok
      exact .more emit one eq (ih ran)

theorem Visit.distinct (ok : Visit h b c v s out) : out.keys.Nodup ∧
    (∀ q ∈ out.keys, q ∉ c.seen) := by
  induction ok with
  | done => exact ⟨.nil,fun _ mem => by cases mem⟩
  | skip skip _ ih =>
    exact ⟨ih.1,fun q m seen => ih.2 q m (skip.skip_monotone seen)⟩
  | exit emit _ _ =>
    refine ⟨List.nodup_cons.mpr ⟨(fun later => by cases later),.nil⟩,?_⟩
    intro q mem
    cases mem with
    | head => exact emit.fresh.1
    | tail _ impossible => cases impossible
  | more emit _ _ _ ih =>
    refine ⟨List.nodup_cons.mpr ⟨fun later => ih.2 _ later ?_,ih.1⟩,?_⟩
    · rw [emit.fresh.2]
      exact .head _
    · intro q mem
      cases mem with
      | head => exact emit.fresh.1
      | tail _ later =>
        intro seen
        apply ih.2 q later
        rw [emit.fresh.2]
        exact .tail _ seen

theorem prefix_keys {xs : List Text} (ok : complete b xs v s = some out) :
    ∃ tail, xs = out.keys ++ tail := by
  induction xs generalizing v s out with
  | nil => cases ok;exact ⟨[],rfl⟩
  | cons k ks ih =>
    rw [complete] at ok
    obtain ⟨⟨e,t⟩,_,ok⟩ := unpack ok
    dsimp only at ok
    cases eq : TryLoop.carry v e with
    | none => rw [eq] at ok;cases ok;exact ⟨ks,rfl⟩
    | some x =>
      rw [eq] at ok
      obtain ⟨_,more,ok⟩ := unpack ok
      cases ok
      obtain ⟨tail,eq⟩ := ih more
      exact ⟨tail,congrArg (List.cons k) eq⟩

end JsProof.Test262.TryForIn
