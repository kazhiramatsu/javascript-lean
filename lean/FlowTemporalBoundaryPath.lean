import FlowTemporalBoundarySteps

/-!
A route lists the intermediate points only. The target still requires
one final body execution. There is no externally imposed 32-step bound
on the declarative relation. A segment is resumable at every interior
point and carries the state produced by its last successful write.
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

open TemporalBoundary (Advances)
variable {x y : Point} {ls rs : List Point}

def route (strict : Bool) (r : Host) (p : Params) (sub back : Bool) :
    Point → List Point → Point → Plan S
  | x,[],y => stop strict r p sub back x y
  | x,m::ms,y => seq (go strict r p sub back x m) (route strict r p sub back m ms y)

def cut (strict : Bool) (r : Host) (p : Params) (sub back : Bool) :
    Point → List Point → Point → Plan S
  | x,[],y => check fun _ _ => y = x
  | x,m::ms,y => seq (go strict r p sub back x m) (cut strict r p sub back m ms y)

theorem route_append : Pass (route strict r p sub back x (ls ++ rs) y) w a t b ↔
    ∃ d u l, Pass (cut strict r p sub back x ls d) w a u l ∧
      Pass (route strict r p sub back d rs y) u l t b := by
  induction ls generalizing w a x with
  | nil =>
    rw [List.nil_append]
    constructor
    · exact fun run => ⟨x,w,a,check_iff.mpr ⟨rfl,rfl,rfl⟩,run⟩
    · rintro ⟨d,u,l,pre,post⟩
      rw [cut,check_iff] at pre
      obtain ⟨rfl,rfl,rfl⟩ := pre
      exact post
  | cons z zs ih =>
    rw [List.cons_append,route,seq_iff]
    constructor
    · rintro ⟨m,c,first,tail⟩
      obtain ⟨d,u,l,pre,post⟩ := ih.mp tail
      exact ⟨d,u,l,seq_iff.mpr ⟨m,c,first,pre⟩,post⟩
    · rintro ⟨d,u,l,pre,post⟩
      obtain ⟨m,c,first,tail⟩ := seq_iff.mp pre
      exact ⟨m,c,first,ih.mpr ⟨d,u,l,tail,post⟩⟩

theorem route_sound (run : Pass (route strict r p sub back x ls y) w a t b) :
    Advances strict r p sub back x.id x.date x.env w a y.id y.date y.env t b := by
  induction ls generalizing w a x with
  | nil =>
    obtain ⟨ran,first⟩ := after_iff.mp run
    obtain ⟨op,assign,read⟩ := step_iff.mp ran
    exact .stop op assign read first
  | cons z zs ih =>
    obtain ⟨u,l,one,later⟩ := seq_iff.mp run
    obtain ⟨ran,again⟩ := after_iff.mp one
    obtain ⟨op,assign,read⟩ := step_iff.mp ran
    exact .next op assign read again (ih later)

theorem route_complete (adv : Advances strict r p sub back i v e w a j z g t b) :
    ∃ ls, Pass (route strict r p sub back ⟨i,v,e⟩ ls ⟨j,z,g⟩) w a t b := by
  induction adv with
  | stop op assigned read first =>
    exact ⟨[],after_iff.mpr ⟨step_iff.mpr ⟨op,assigned,read⟩,first⟩⟩
  | @next _ _ _ _ _ j z t b _ f _ _ _ _ _ op assigned read again _ ih =>
    obtain ⟨ls,later⟩ := ih
    exact ⟨⟨j,z,f⟩::ls,seq_iff.mpr ⟨t,b,after_iff.mpr
      ⟨step_iff.mpr ⟨op,assigned,read⟩,again⟩,later⟩⟩

end JsProof.Test262.TemporalBoundaryComposition
