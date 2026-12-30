import Test262TemporalTimeRetryWrite
import Test262TemporalOptionalProgram

/-!
The same invocation occurs before and after the property write. The
first attempt must enter with valid arguments and fail because no time
unit is present. A compare argument is constructed on each attempt.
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

structure Program where
  site : Site
  binding : Option Fixture
  attempt : Attempt
  minute : Int
  expect : Expect
  deriving Lean.ToExpr

def Program.step (p : Program) : TemporalLeap.Step := ⟨false,p.attempt,none⟩

def Program.enabled (p : Program) :=
  TemporalOptional.permitted p.site && decide (TemporalOptional.arg p.site = .time) &&
  TemporalInvalid.prepared p.site p.binding && p.attempt.admitted p.site p.binding &&
  TemporalLeap.useReject p.site p.step

def peer (b : Option Fixture) (v : Payload) : Attempt → Bool
  | .compare _ x => decide (TemporalRecord.other b x = some v)
  | _ => true

def check (helpers : Bool) (p : Program) :=
  p.enabled && (p.expect.usesHelper == helpers) &&
  (TemporalOptional.convert p.site (minutes p.minute)).any fun v =>
    peer p.binding v p.attempt && (TemporalOptional.compute p.site p.binding v).any fun out =>
      out.valid && TemporalText.matchesAnswer none p.expect out

structure Checked (helpers : Bool) (p : Program) (v : Payload) (out : ISO.Result) : Prop where
  permitted : TemporalOptional.permitted p.site = true
  family : TemporalOptional.arg p.site = .time
  setup : TemporalInvalid.prepared p.site p.binding = true
  allowed : p.attempt.admitted p.site p.binding = true
  ordinary : TemporalLeap.useReject p.site p.step = true
  helper : p.expect.usesHelper = helpers
  arg : TemporalOptional.Converted p.site (minutes p.minute) v
  compare : peer p.binding v p.attempt = true
  value : TemporalOptional.Computed p.site p.binding v out
  valid : out.valid = true
  observed : TemporalText.matchesAnswer none p.expect out = true

variable {S : Type} {w t u m z : World S} {r : Realm} {e : TypeErrorInfo}
  {s : Site} {b : Option Fixture} {a : Attempt} {i j : ObjectId} {n : Int}
  {strict helpers : Bool} {v : Payload} {out : ISO.Result}
variable {p : Program}

theorem checked (h : check helpers p = true) : ∃ v out, Checked helpers p v out := by
  simp only [check,Program.enabled,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨ok,time⟩,setup⟩,allow⟩,rej⟩,helper⟩,hit⟩ := h
  obtain ⟨v,fields,next⟩ := TemporalOptional.some_hit hit
  rw [Bool.and_eq_true] at next
  obtain ⟨out,run,answer⟩ := TemporalOptional.some_hit next.2
  rw [Bool.and_eq_true] at answer
  exact ⟨_,_,ok,time,setup,allow,rej,helper,TemporalOptional.converted fields,next.1,
    TemporalOptional.computed run,answer.1,answer.2⟩

def Begin (strict : Bool) (r : Realm) (p : Program) (i j : ObjectId) (w t : World S) :=
  TemporalBuiltin.Resolved strict w.heap r.root r.fn p.site.target ∧
    Entered r p.site p.binding w i (.object j) false p.attempt t

theorem beginCall (strict : Bool) (j : ObjectId) (ok : Checked helpers p v out)
    (live : Global r e p.site w) (ctx : Bound r w p.site p.binding i) :
    ∃ t, Begin strict r p i j w t ∧ w.extendsHeap t := by
  obtain ⟨_,entry,more⟩ := TemporalLeap.enter_arguments (x := p.step) (.object j)
    live.site ctx ok.allowed ok.ordinary
  exact ⟨_,⟨live.site.resolved strict,entry⟩,more⟩

def Rejected (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program)
    (i j : ObjectId) (w t : World S) :=
  ∃ u, Begin strict r p i j w u ∧ Empty r u j ∧
    TemporalOptional.convert p.site [] = none ∧ TemporalTypes.Caught r e u t .type

theorem rejectEmpty (strict : Bool) (ok : Checked helpers p v out)
    (live : Global r e p.site w) (clean : Clean r w)
    (ctx : Bound r w p.site p.binding i) (held : Stored r [] j w) :
    ∃ t, Rejected strict r e p i j w t ∧ w.extendsHeap t := by
  obtain ⟨_,step,ext⟩ := beginCall strict j ok live ctx
  have got := empty (clean.preserved ext) (held.preserved ext)
  have missing : TemporalOptional.convert p.site [] = none := by
    rw [TemporalOptional.convert,ok.family]; rfl
  obtain ⟨_,caught,more⟩ := TemporalTypes.caught (live.preserved ext) .type
  exact ⟨_,⟨_,step,got,missing,caught⟩,World.append ext more⟩

end JsProof.Test262.TemporalTimeRetry
