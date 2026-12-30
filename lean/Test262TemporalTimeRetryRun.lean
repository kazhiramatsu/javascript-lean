import Test262TemporalTimeRetryCall

/-!
Carry the world produced by the throw into the assignment and the
second call. Both invocations share the initially allocated object.
The second result uses the exact time difference or composition rule
and the original assertion, including its sign and subsecond fields.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTimeRetry
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Site Realm Live Fixture Attempt Operand Op)
open TemporalTypes (Part Bag Made Stored Access Clean Global TypeErrorInfo)
open TemporalText (Bound Expect Returned)
open GeneratorMeta (V key ascii)
open TemporalLeap (Entered Copies)

variable {S : Type} {w t u m z : World S} {r : Realm} {e : TypeErrorInfo}
  {s : Site} {b : Option Fixture} {a : Attempt} {i j : ObjectId} {n : Int}
  {strict helpers : Bool} {v : Payload} {out : ISO.Result}
variable {p : Program}

structure Present (r : Realm) (w : World S) (j : ObjectId) (p : Program) (v : Payload) : Prop where
  data : Stored r (minutes p.minute) j w
  ordinary : w.internal j = none
  reads : Access w j (minutes p.minute) TemporalTypes.timeKeys .proceed
  minute : TemporalTypes.Seen w j .minute (some (.int p.minute))
  result : TemporalOptional.Civil .time (minutes p.minute) v

theorem present (ok : Checked helpers p v out) (held : Stored r (minutes p.minute) j w)
    (clean : Clean r w) : Present r w j p v := by
  have civil : TemporalOptional.Civil .time (minutes p.minute) v := by
    cases ok.arg with
    | time _ c => rw [ok.family] at c; exact c
    | span h _ => rw [ok.family] at h; cases h
  exact ⟨held,held.2,TemporalTypes.access held clean civil.numeric,
    held.read clean .minute,civil⟩

def Success (strict : Bool) (r : Realm) (p : Program) (i j : ObjectId)
    (w t : World S) :=
  ∃ u a v out, Begin strict r p i j w u ∧ Present r u j p v ∧
    Copies r u ⟨v,.utc⟩ p.binding p.attempt a ∧ peer p.binding v p.attempt = true ∧
    TemporalOptional.Computed p.site p.binding v out ∧ Returned r a out t ∧
    TemporalText.matchesAnswer none p.expect out = true ∧ Stored r (minutes p.minute) j t

theorem retry (strict : Bool) (ok : Checked helpers p v out) (live : Global r e p.site w)
    (clean : Clean r w) (ctx : Bound r w p.site p.binding i)
    (held : Stored r (minutes p.minute) j w) :
    ∃ t, Success strict r p i j w t ∧ w.extendsHeap t := by
  obtain ⟨_,step,ext⟩ := beginCall strict j ok live ctx
  have read := present ok (held.preserved ext) (clean.preserved ext)
  obtain ⟨a,made,later⟩ := TemporalLeap.copies (v := ⟨v,.utc⟩) step.2 ok.arg.valid
  obtain ⟨_,result,more⟩ := TemporalText.returned r a ok.valid
  have preserved := World.append ext (World.append later more)
  exact ⟨_,⟨_,_,_,_,step,read,made,ok.compare,ok.value,result,ok.observed,
    held.preserved preserved⟩,preserved⟩

def Executed (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program) (w t : World S) :=
  ∃ i j a b c d,
    TemporalInvalid.Setup r w p.binding i a ∧ Made r a [] j b ∧
    Rejected strict r e p i j b c ∧ Assigned r j p.minute c d ∧
    Success strict r p i j d t ∧ w.extendsHeap t

theorem execute (strict : Bool) (ok : Checked helpers p v out)
    (live : Global r e p.site w) (clean : Clean r w) :
    ∃ t, Executed strict r e p w t := by
  obtain ⟨i,a,setup,ctx,wa⟩ := TemporalText.bound r w ok.setup
  obtain ⟨j,b,made,held,ab⟩ := TemporalTypes.made r a []
  have wb := World.append wa ab
  obtain ⟨c,failed,bc⟩ := rejectEmpty strict ok (live.preserved wb)
    (clean.preserved wb) (ctx.preserved ab) held
  obtain ⟨d,assigned,ad⟩ := assign p.minute (clean.preserved (World.append wb bc))
    made.1 (World.append ab bc) (held.preserved bc)
  have wd := World.append wa ad
  obtain ⟨_,passed,dt⟩ := retry strict ok (live.preserved wd)
    (clean.preserved wd) (ctx.preserved ad) assigned.stored
  exact ⟨_,i,j,a,b,c,d,setup,made,failed,assigned,passed,World.append wd dt⟩

structure Verified (helpers strict : Bool) (p : Program) : Prop where
  helper : p.expect.usesHelper = helpers
  runs : ∀ {S : Type} {r : Realm} {e : TypeErrorInfo} {w : World S},
    Global r e p.site w → Clean r w → ∃ t, Executed strict r e p w t

theorem verified (ok : check helpers p = true) (strict : Bool) : Verified helpers strict p := by
  obtain ⟨_,_,good⟩ := checked ok
  exact ⟨good.helper,fun live clean => execute strict good live clean⟩

theorem realized (ok : Verified helpers strict p) :
    ∃ r e, ∃ w t : World Unit, Global r e p.site w ∧ Clean r w ∧ Executed strict r e p w t := by
  obtain ⟨r,e,w,live,clean⟩ := possible p.site
  obtain ⟨t,run⟩ := ok.runs live clean
  exact ⟨r,e,w,t,live,clean,run⟩

end JsProof.Test262.TemporalTimeRetry
