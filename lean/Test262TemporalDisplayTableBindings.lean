import Test262TemporalDisplayTablePlan

/-!
Tables can refer to already bound durations or construct a fresh
receiver in the first element of each pair. The display-unit form
binds its receiver once outside the table.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayTable
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalInvalid (Realm Site Live text)
open TemporalPrecision (Entries Bag Pristine)
open TemporalStringPrecision (Saved Bound site)
open TemporalFractionalDigits (Address Known Names Query Observed)
open TemporalTypes (Available)
open TemporalLex (Reader take word string endTest)
open TemporalFractionalDigits (addName initial Created)

inductive Introduced (strict : Bool) (r : Realm) (f : Family) :
    World S → Address → Names → List Decl → World S → Address → Names → Prop where
  | done {w d ns} : Introduced strict r f w d ns [] w d ns
  | more {w u t : World S} {d ns rest name v i e out} {input : Input} :
      input.family = f → TemporalFractionalDigits.lookup name ns = none → Created strict r w name input v i u →
      Introduced strict r f u (addName d name i) ((name,v)::ns) rest t e out →
      Introduced strict r f w d ns ((name,input)::rest) t e out

variable {S : Type} {r : Realm} {w u t : World S} {f : Family} {strict : Bool}
  {fn i j a : ObjectId} {d : Address} {ns out : Names} {v : Payload} {x : Row} {m : Mode}

theorem introduce {decls} (live : Live r (site f) w) (known : Known d strict r f w ns)
    (ok : bindings f ns decls = some out) :
    ∃ t e, Introduced strict r f w d ns decls t e out ∧
      Known e strict r f t out ∧ w.extendsHeap t := by
  induction decls generalizing w d ns with
  | nil =>
    cases ok
    exact ⟨_,_,.done,known,World.unchanged _⟩
  | cons arg decls ih =>
    obtain ⟨name,input⟩ := arg
    rw [bindings] at ok
    split at ok
    · rename_i ready
      obtain ⟨family,h⟩ := ready
      cases hit : input.evaluate with
      | none => rw [hit] at ok; cases ok
      | some v =>
        rw [hit] at ok
        obtain ⟨i,u,step,grow⟩ := TemporalFractionalDigits.create strict name
          (by rw [family]; exact live) hit
        have saved := (known.keep grow).add (step.source.2.2.1.trans family) step.initialized step.saved
        obtain ⟨t,e,tail,hold,ext⟩ := ih (live.preserved grow) saved ok
        exact ⟨_,_,.more family h step tail,hold,World.append grow ext⟩
    · cases ok

inductive Selected (strict : Bool) (r : Realm) (d : Address) (w : World S) (v : Payload) :
    Arg → ObjectId → World S → Prop where
  | fresh {input : Input} {i t} : input.Valid v →
      TemporalBuiltin.Resolved strict w.heap r.root r.ctor (.ctor input.family.name) →
      w.create r.prototype v = some (i,t) → w.Created r.prototype v i t →
      Selected strict r d w v (.inlineInput input) i t
  | name {id} : TemporalBuiltin.Bound strict id (d id) → Saved r w v (d id) →
      Selected strict r d w v (.name id) (d id) w
  | unit {id k} : TemporalBuiltin.Bound strict id (d id) → Saved r w v (d id) →
      Selected strict r d w v (.unit id k) (d id) w

theorem select {arg : Arg} (live : Live r (site f) w) (known : Known d strict r f w ns)
    (family : v.family = f) (hit : arg.evaluate ns = some v) :
    ∃ i t, Selected strict r d w v arg i t ∧ Saved r t v i ∧ w.extendsHeap t := by
  cases arg with
  | inlineInput input =>
    have good := TemporalConstruct.valid (input := input) hit
    have eq := good.2.2.1.symm.trans family
    obtain ⟨i,t,made,fresh⟩ := World.created w r.prototype good.2.2.2
    rw [← eq] at live
    exact ⟨_,_,.fresh good (TemporalBuiltin.resolved strict (.ctor live.first)) made fresh,
      ⟨⟨v,fresh.2.2.2.1,rfl,fresh.1,fresh.2.2.1⟩,fresh.2.2.2.1⟩,fresh.2.2.2.2.2.2⟩
  | name id =>
    obtain ⟨_,bind,saved⟩ := known id v hit
    exact ⟨_,_,.name bind saved,saved,World.unchanged _⟩
  | unit id k =>
    obtain ⟨_,bind,saved⟩ := known id v hit
    exact ⟨_,_,.unit bind saved,saved,World.unchanged _⟩

end JsProof.Test262.TemporalDisplayTable
