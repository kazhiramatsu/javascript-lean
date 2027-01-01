import FlowTemporalBoundaryPath

/-!
An iteration sequence always has a last step, even for a start date
already on day one. Its cursor names and calendar frames agree with the
original relational semantics.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundaryComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At)
open TemporalDay (Extension)
open Civil.Shift (Amount)
open TemporalBoundary (Host Entry Source Start variables cursor)
open TopLevel (Env)
open TemporalDense
variable {S α : Type} {w t u m : World S} {a b l : Calendars}
  {i j h id : ObjectId} {k : Nat} {v z out : DateValue} {d : Amount} {src : Source}
  {r : Host} {strict sub back : Bool} {p : Params} {pr : TemporalBoundary.Program}
  {e f g : Env} {ds : List (Entry Amount)} {xs : List (Entry Start)}

open TemporalBoundary (Progress Advances)

def advance (strict : Bool) (r : Host) (p : Params) (sub back : Bool)
    (x y : Point) : Plan S :=
  choose fun ls => route strict r p sub back x ls y

theorem advance_iff :
    Pass (advance strict r p sub back ⟨i,v,e⟩ ⟨j,z,g⟩) w a t b ↔
      Advances strict r p sub back i v e w a j z g t b := by
  rw [advance,choose_iff]
  exact ⟨fun ⟨_,run⟩ => route_sound run,route_complete⟩

def Frame (back : Bool) (e g : Env) : Prop :=
  TemporalChain.Vars variables g ∧ g.locals = e.locals ∧
    ∀ q, q ≠ cursor back → g.target.own q = e.target.own q

def progress (strict : Bool) (r : Host) (p : Params) (sub back : Bool) (x y : Point) : Plan S :=
  capture fun w a =>
    seq (advance strict r p sub back x y) <|
      see strict y.env (cursor back) (.object y.id) <|
        check fun t b => At r.host p y.date t b y.id ∧ Extension w a t b ∧ Frame back x.env y.env

theorem progress_iff :
    Pass (progress strict r p sub back ⟨i,v,e⟩ ⟨j,z,g⟩) w a t b ↔
      Progress strict r p sub back i v e w a j z g t b := by
  rw [progress,capture_iff,seq_iff]
  constructor
  · rintro ⟨m,l,run,last⟩
    obtain ⟨read,done⟩ := see_iff.mp last
    obtain ⟨⟨slot,keep,vars,locals,other⟩,rfl,rfl⟩ := check_iff.mp done
    exact ⟨advance_iff.mp run,slot,keep,vars,read,locals,other⟩
  · intro h
    exact ⟨t,b,advance_iff.mpr h.trace,see_iff.mpr ⟨h.read,check_iff.mpr
      ⟨⟨h.slot,h.kept,h.vars,h.locals,h.other⟩,rfl,rfl⟩⟩⟩

theorem first_day (run : Pass (advance strict r p sub back ⟨i,v,e⟩ ⟨j,z,g⟩) w a t b) :
    z.place.day = 1 := by
  have path := advance_iff.mp run
  clear run
  induction path with
  | stop _ _ _ day => exact day
  | next _ _ _ _ _ ih => exact ih

end JsProof.Test262.TemporalBoundaryComposition
