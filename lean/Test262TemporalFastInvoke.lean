import Test262TemporalFastEnter

/-!
On the second comparison operand the slot is read only after the first
copy has been made. The argument keeps its original getters and internal
state all the way through the return from the callback.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFast
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Fast
open TemporalInvalid (Site Realm Live Ready)
open TemporalText (Expect)
open GeneratorMeta (key V ascii)

open TemporalText (Fresh Returned)

inductive Convert (r : Realm) (w : World S) (f : Family) (i : ObjectId) (v : Gift) :
    Task → Option Payload → World S → Prop where
  | copy : NoReads w f v i → Convert r w f i v .copy none w
  | member : NoReads w f v i → Fresh r w ⟨v.argument,.utc⟩ z →
      Convert r w f i v (.member input) (some y) z
  | left : NoReads w f v i → Fresh r w ⟨v.argument,.utc⟩ t → Fresh r t ⟨y,.utc⟩ z →
      Convert r w f i v (.compare true name) (some y) z
  | right : Fresh r w ⟨y,.utc⟩ t → NoReads t f v i → Fresh r t ⟨v.argument,.utc⟩ z →
      Convert r w f i v (.compare false name) (some y) z

variable {S : Type} {s : Site} {r : Realm} {w u t z : World S}
  {xs : Scope} {e : Env} {i : ObjectId} {c : Trial} {v : Gift}
  {peer : Option Payload} {out : ISO.Result} {task : Task}

theorem conversions {base : World S} {proto h}
    (p : Prepared proto v.helper.keys base i v.source w)
    (valid : Given h s.family v) (entry : Entered r s xs e w i task peer u)
    (wu : w.extendsHeap u) : ∃ z, Convert r u s.family i v task peer z ∧ u.extendsHeap z := by
  have read := valid.available p wu
  obtain ⟨t,fresh,ut⟩ := TemporalText.fresh r u (v := ⟨v.argument,.utc⟩) valid.safe
  cases task with
  | copy => cases entry; exact ⟨_,.copy read,World.unchanged _⟩
  | member a => cases entry; exact ⟨_,.member read fresh,ut⟩
  | compare left name =>
    cases peer with
    | none => cases entry
    | some y =>
      have ok := entry.peerValid
      cases left
      · obtain ⟨m,other,um⟩ := TemporalText.fresh r u (v := ⟨y,.utc⟩) ok
        obtain ⟨_,copy,mz⟩ := TemporalText.fresh r m (v := ⟨v.argument,.utc⟩) valid.safe
        exact ⟨_,.right other (valid.available p (World.append wu um)) copy,World.append um mz⟩
      · obtain ⟨_,other,tz⟩ := TemporalText.fresh r t (v := ⟨y,.utc⟩) ok
        exact ⟨_,.left read fresh other,World.append ut tz⟩

def Invoke (strict : Bool) (r : Realm) (s : Site) (xs : Scope) (e : Env) (c : Trial)
    (w z : World S) : Prop :=
  ∃ v peer out i q u t,
    Good s xs c v peer out ∧
    Prepared (r.prototype v.source.family) v.helper.keys w i v.source q ∧
    TemporalBuiltin.Resolved strict q.heap r.root r.fn s.target ∧
    Entered r s xs e q i c.task peer u ∧ Convert r u s.family i v c.task peer t ∧
    Returned r t out z ∧ Guarded v.helper.keys z i v.source

theorem invoke (strict : Bool) (live : Live r s w) (frame : Frame r w s.family xs e)
    (ok : trial s xs c = true) :
    ∃ z, Invoke strict r s xs e c w z ∧ w.extendsHeap z := by
  obtain ⟨v,peer,out,h⟩ := good ok
  obtain ⟨i,q,init,wq⟩ := prepare w (r.prototype v.source.family) v.source v.helper.unique
  have active := live.preserved wq
  obtain ⟨u,entry,qu⟩ := enter i active (frame.more wq) h.input
  obtain ⟨t,converted,ut⟩ := conversions init h.ready entry qu
  obtain ⟨_,done,tz⟩ := TemporalText.returned r t h.valid
  have qz := World.append qu (World.append ut tz)
  exact ⟨_,⟨_,_,_,_,_,_,_,h,init,active.resolved strict,entry,converted,done,init.after qz⟩,
    World.append wq qz⟩

end JsProof.Test262.TemporalFast
