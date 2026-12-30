import Test262TemporalPartialBuild

/-!
Each assertion looks up the method on the original receiver,
evaluates the argument in the arrow, and enters the builtin before
type checking the argument. The exception is fresh and its inherited
constructor identifies the realm's TypeError.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPartial
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii guarded unpack)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Global Clean Part Bag Atom readValue Sample)
open Objects.Temporal.Partial (Getter Property excluded)
open ISO.Bounds (Stamp)
open TemporalRelations (Source Definition Suitable)
variable {S : Type} {w t u : World S} {r : Realm} {f g : Family} {e : TypeErrorInfo}
  {i j : ObjectId} {xs : Bag} {x : V} {strict : Bool}

structure Call (strict : Bool) (r : Realm) (e : TypeErrorInfo) (f : Family) (i : ObjectId)
    (x : V) (w t : World S) : Prop where
  listed : TemporalBuiltin.Resolved strict w.heap r.root r.fn (site f).target
  invoke : r.calls r.fn = true
  receiver : TemporalInvalid.Enters (site f) w i [x]
  refuses : Rejected f w x
  thrown : TemporalTypes.Caught r e w t .type
  frame : w.extendsHeap t

theorem call (strict : Bool) (h : Home r e f w) (obj : Ready r w f i) (ev : Evidence r f w x) :
    ∃ t, Call strict r e f i x w t := by
  obtain ⟨t,throws,ext⟩ := TemporalTypes.caught h.global .type
  exact ⟨t,h.global.site.resolved strict,h.global.site.callable,
    TemporalInvalid.enters (s := site f) obj _,ev.reject h,throws,ext⟩

def Member (r : Realm) (f : Family) (i : ObjectId) (w : World S) :=
  TemporalInvalid.MemberLookup r (site f) w i

theorem member (h : Home r e f w) (obj : Ready r w f i) : Member r f i w :=
  TemporalInvalid.Ready.method (s := site f) obj h.global.site rfl

inductive Direct (strict : Bool) (r : Realm) (e : TypeErrorInfo) (f : Family) (i : ObjectId) :
    List Argument → World S → World S → Prop
  | done {w : World S} : Direct strict r e f i [] w w
  | step {a : Argument} {args : List Argument} {x : V} {w t u v : World S} :
      Member r f i w → Evaluate strict r i w a x t → Call strict r e f i x t u →
      Direct strict r e f i args u v → Direct strict r e f i (a::args) w v

theorem direct (strict : Bool) (h : Home r e f w) (obj : Ready r w f i)
    {args : List Argument} (ok : args.all (Argument.bad f) = true) :
    ∃ t, Direct strict r e f i args w t ∧ w.extendsHeap t := by
  induction args generalizing w with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons a args ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨x,t,did,ev,wt⟩ := evaluate strict h obj ok.1
    obtain ⟨u,called⟩ := call strict (h.more wt) (obj.preserved wt) ev
    have wu := World.append wt called.frame
    obtain ⟨_,rest,uv⟩ := ih (h.more wu) (obj.preserved wu) ok.2
    exact ⟨_,.step (member h obj) did called rest,World.append wu uv⟩

end JsProof.Test262.TemporalPartial
