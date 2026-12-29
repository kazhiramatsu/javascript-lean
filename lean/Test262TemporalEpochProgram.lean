import Test262TemporalEpochStep

/-!
The source is allocated before any peer. Check its slot again after
allocation of the method arguments and any first comparison copy. The
same point and the same peer survive both comparison directions.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalEpoch
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Epoch
open TemporalInvalid (Op Site Realm Live Ready Attempt Fixture)
open TemporalText (Expect Bound)
open GeneratorMeta (key V ascii)
open TemporalRound (Point)
open TemporalLeap (argument permitted invoke useReject Entered Copies)
open Rounding (Civil)

open TemporalInfinity (Along Sequence sequenceAt)
open TemporalRound (Held Converted Created)
open TemporalLeap (enter_arguments copies)
open TemporalText (Returned)

structure Program where
  input : Input
  binding : Option Fixture
  site : Site
  steps : List Step
  deriving Lean.ToExpr

def check (helpers : Bool) (p : Program) :=
  permitted p.site && TemporalInvalid.prepared p.site p.binding &&
  !p.steps.isEmpty && (p.steps.any (fun x => x.expect.helper) == helpers) &&
    (TemporalRound.prepare p.input).any fun a =>
      (read (argument p.site) a).any fun v => p.steps.all (test p.site p.binding v)

variable {S : Type} {r : Realm} {s : Site} {b : Option Fixture}
  {w u t z : World S} {i j : ObjectId} {x : Step} {strict helpers : Bool}
  {a : Point} {v : ISO.Reading} {p : Program}

def Call (strict : Bool) (r : Realm) (s : Site) (b : Option Fixture)
    (i j : ObjectId) (a : Point) (v : ISO.Reading) (x : Step) (w z : World S) :=
  TemporalBuiltin.Resolved strict w.heap r.root r.fn s.target ∧
  ∃ out u t, Checked s b v x out ∧ Entered r s b w i (.object j) false x.call u ∧
    Held r u a j ∧ Read (argument s) a v ∧ Copies r u v b x.call t ∧ Returned r t out z

theorem call (strict : Bool) (live : Live r s w) (ctx : Bound r w s b i)
    (held : Held r w a j) (fields : Read (argument s) a v) (ok : test s b v x = true) :
    ∃ z, Call strict r s b i j a v x w z ∧ w.extendsHeap z := by
  obtain ⟨_,h⟩ := checked ok
  obtain ⟨_,entry,wu⟩ := enter_arguments (.object j) live ctx (x := x.raw) h.admitted h.options
  obtain ⟨_,fresh,ut⟩ := copies entry fields.valid
  obtain ⟨_,done,tz⟩ := TemporalText.returned r _ h.valid
  exact ⟨_,⟨live.resolved strict,_,_,_,h,entry,held.more wu,fields,fresh,done⟩,
    World.append wu (World.append ut tz)⟩

def Executed (strict : Bool) (r : Realm) (p : Program) (w t : World S) :=
  ∃ a v j u i y, Converted p.input a ∧ Read (argument p.site) a v ∧
    Created r w a j u ∧ TemporalInvalid.Setup r u p.binding i y ∧
    Sequence (Call strict r p.site p.binding i j a v) p.steps y t ∧ Held r t a j

structure Verified (helpers strict : Bool) (p : Program) : Prop where
  supported : permitted p.site = true
  nonempty : (!p.steps.isEmpty) = true
  harness : p.steps.any (fun x => x.expect.helper) = helpers
  runs : ∀ {S : Type} {r : Realm} {w : World S}, Live r p.site w →
    ∃ t, Executed strict r p w t ∧ w.extendsHeap t

theorem verified (ok : check helpers p = true) (strict : Bool) : Verified helpers strict p := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨supported,init⟩,nonempty⟩,harness⟩,all⟩ := ok
  cases pa : TemporalRound.prepare p.input with
  | none => rw [pa] at all; cases all
  | some a =>
    rw [pa,Option.any_some] at all
    cases get : read (argument p.site) a with
    | none => rw [get] at all; cases all
    | some v =>
      rw [get,Option.any_some] at all
      have cv := TemporalRound.converted pa
      have fields := read_fields get
      refine ⟨supported,nonempty,harness,?_⟩
      intro S r w live
      obtain ⟨j,u,build,held,wu⟩ := TemporalRound.create r w cv.valid
      obtain ⟨i,y,setup,ctx,uy⟩ := TemporalText.bound r u init
      have each : Along (Call strict r p.site p.binding i j a v) p.steps y := by
        intro step mem z yz
        have uz := World.append uy yz
        exact call strict (live.preserved (World.append wu uz)) (ctx.preserved yz)
          (held.more uz) fields (Leap.every all _ mem)
      obtain ⟨_,seq,yt⟩ := sequenceAt each 0
      have ut := World.append uy yt
      exact ⟨_,⟨_,_,_,_,_,_,cv,fields,build,setup,seq,held.more ut⟩,World.append wu ut⟩

theorem realized (valid : Verified helpers strict p) :
    ∃ r, ∃ w t : World Unit, Live r p.site w ∧ Executed strict r p w t ∧ w.extendsHeap t := by
  have live := TemporalInvalid.Example.live p.site
  obtain ⟨_,run,ext⟩ := valid.runs live
  exact ⟨_,_,_,live,run,ext⟩

end JsProof.Test262.TemporalEpoch
