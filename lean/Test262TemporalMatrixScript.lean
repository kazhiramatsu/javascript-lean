import Test262TemporalMatrixLoops
import Test262TemporalMatrixCertificate

/-!
Instantiate the complete Script scope before the first initializer.
The tests binding remains in its temporal dead zone as its elements
are evaluated. Initialize it exactly once before opening the iterator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMatrix
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State storedDate Scope)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)

variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j id : ObjectId} {v z : DateValue} {x : Case} {q : Row}
  {strict : Bool} {p : Program}
variable {ds : List Statement} {last : Store}

theorem noHoist (ok : ds.all allowed) : TemporalMove.hoist (scope ds) = false := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases d <;> first | contradiction | exact ih tail

theorem declarations (strict : Bool) (s : State r.prior c st e w a) (sc : Scope st e (scope ds))
    (ok : TemporalMove.run c st ds = some last) :
    ∃ f t b, TemporalMove.Executes strict r.prior c e w a ds f t b ∧ Extension w a t b ∧
      State r.prior c last f t b ∧ Pending f [tableName] := by
  induction ds generalizing st e w a with
  | nil =>
    cases ok
    exact ⟨e,w,a,.done,same (World.unchanged _) _,s,sc.1⟩
  | cons x xs ih =>
    rw [TemporalMove.run] at ok
    obtain ⟨next,one,later⟩ := Shift.unpack ok
    obtain ⟨f,t,b,step,ex,more,post⟩ := TemporalMove.progress (head := x)
      (xs := scope xs) strict s sc one
    obtain ⟨z,u,h,rest,keep,final,names⟩ := ih post more later
    exact ⟨z,u,h,.next step rest,ex.trans keep,final,names⟩

def Realized (strict : Bool) (c : Context) (p : Program) (r : Host)
    (w : World S) (a : Calendars) (target : Object) :=
  ∃ e f g m slots ys i u t b, TemporalMove.Prepared strict (scope p.declarations) target e ∧
    TemporalMove.Executes strict r.prior c e w a p.declarations f m slots ∧
    f.read (.script strict) tableName = none ∧
    Literal r (WriteRow r c f slots S) p.entries m ys i u ∧
    Initialized (.script strict) f tableName (.object i) g ∧
    g.read (.script strict) tableName = some (.object i) ∧
    Loop r i Entry.cell (Outer strict r c g.target p.message) ys u slots t b ∧
    Extension w a t b

theorem realized (strict : Bool) (ok : verify c p) (live : Ready r c.p w) (a : Calendars)
    (target : Object) : Realized strict c p r w a target := by
  obtain ⟨safe,hit⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pre,_⟩ := Bool.and_eq_true_iff.mp safe
  obtain ⟨names,size⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨only,sep⟩ := Bool.and_eq_true_iff.mp names
  obtain ⟨e,start,sc⟩ := TemporalMove.setup strict target sep (by
    intro bad
    rw [noHoist only] at bad
    contradiction)
  have initial : State r.prior c {} e w a := ⟨live.live.before,by intro q y h;cases h⟩
  split at hit
  · next st work =>
    obtain ⟨f,m,slots,steps,wm,state,pending⟩ := declarations (r := r) strict initial sc work
    obtain ⟨ys,i,u,build,table,mu,_,present⟩ := literal r stored (rows (r := r) state hit)
      (of_decide_eq_true size)
    obtain ⟨g,init,_⟩ := pending.start (.script strict) (.object i)
    have wu := wm.trans (same mu slots)
    have before := live.keep wu.kept
    obtain ⟨t,b,run,ut⟩ := loop before (outer strict g.target p.message before present) table
    exact ⟨e,f,g,m,slots,ys,i,u,t,b,start,steps,init.tdz,build,init,(init.now.read _).1,
      run,wu.trans ut⟩
  · contradiction

end JsProof.Test262.TemporalMatrix
