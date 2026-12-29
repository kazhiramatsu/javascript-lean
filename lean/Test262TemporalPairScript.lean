import Test262TemporalPairLoop

/-!
Declaration instantiation reserves the tests binding. All dates and
options are evaluated before the table is built. The resulting objects
and the fresh iterator are then threaded through every row.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPair
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State names Scope)
open TemporalMatrix (Ready Entry)
open TemporalBoundary (num)
open GeneratorMeta (ascii)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)


open TemporalMatrix (Literal Loop scope tableName noHoist declarations literal loop)

variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j id : ObjectId} {v z : DateValue} {x : Sample} {q : Row}
  {strict : Bool} {p : Program}


def Realized (strict : Bool) (c : Context) (p : Program) (r : Host)
    (w : World S) (a : Calendars) (target : Object) :=
  ∃ e f g m slots ys i u t b, TemporalMove.Prepared strict (scope p.declarations) target e ∧
    TemporalMove.Executes strict r.prior c e w a p.declarations f m slots ∧
    f.read (.script strict) tableName = none ∧
    Literal r (Write r c f slots S) p.entries m ys i u ∧
    Initialized (.script strict) f tableName (.object i) g ∧
    g.read (.script strict) tableName = some (.object i) ∧
    Loop r i Entry.cell (Iteration strict r c g.target) ys u slots t b ∧
    Extension w a t b

theorem realized (strict : Bool) (ok : verify c p) (live : Full r c.p w) (a : Calendars)
    (target : Object) : Realized strict c p r w a target := by
  obtain ⟨safe,hit⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pre,_⟩ := Bool.and_eq_true_iff.mp safe
  obtain ⟨names,size⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨only,sep⟩ := Bool.and_eq_true_iff.mp names
  obtain ⟨e,start,sc⟩ := TemporalMove.setup strict target sep (by
    intro bad
    rw [noHoist only] at bad
    contradiction)
  have initial : State r.prior c {} e w a := ⟨live.ready.live.before,by intro q y h;cases h⟩
  split at hit
  · next st work =>
    obtain ⟨f,m,slots,steps,wm,state,pending⟩ := declarations (r := r) strict initial sc work
    obtain ⟨ys,i,u,build,table,mu,_,present⟩ := literal r stored (rows (r := r) state hit)
      (of_decide_eq_true size)
    obtain ⟨g,init,_⟩ := pending.start (.script strict) (.object i)
    have wu := wm.trans (same mu slots)
    have before := live.keep wu.kept
    obtain ⟨t,b,run,ut⟩ := loop before.ready (closed strict g.target before present) table
    exact ⟨e,f,g,m,slots,ys,i,u,t,b,start,steps,init.tdz,build,init,(init.now.read _).1,
      run,wu.trans ut⟩
  · contradiction

end JsProof.Test262.TemporalPair
