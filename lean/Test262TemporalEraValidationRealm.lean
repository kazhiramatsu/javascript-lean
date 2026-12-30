import Test262TemporalEraValidationInstance

/-!
Each literal is a fresh argument object. On the successful path
recover the brand and instanceof result in the same heap. On failure
allocate the indicated error and inspect its inherited constructor.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalEraValidation
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil EraValidation
open TemporalTypes (TypeErrorInfo Fault)
open TemporalInvalid (Realm Site)
open GeneratorMeta (ascii key str)
open TemporalLunarDelta (numeric present allRead)
open Objects.Intl hiding Request
open TemporalTypes (Global Caught)
open TemporalMonthBound (LiteralObject literal)
open TemporalMonthCap (Allocated Dense allocate)
open TemporalLunarDelta (Preserves)

variable {g : Scenario} {a : Row} {p : Program} {f : Fault}
variable {q : Request} {v : Payload} {yes : Bool}
variable {S : Type} {w u t : World S} {r : Realm} {e : TypeErrorInfo} {i j n : Nat}

def Returned (strict : Bool) (r : Realm) (g : Scenario) (a : Row) (converted : Bool)
    (w t : World S) :=
  TemporalBuiltin.Resolved strict w.heap r.root r.fn (site g).target ∧
    ∃ u x i, LiteralObject r w (arguments g a converted) u ∧
      Accepted (request g a converted) x ∧ World.Created u r.prototype x i t ∧
      t.slots i g.family = true ∧ Tested r t g i

theorem built (strict : Bool) (live : Live r e g w) (ordinary : TagOrder.ordinary (arguments g a yes))
    (ok : Accepted (request g a yes) v) : ∃ t, Returned strict r g a yes w t ∧ w.extendsHeap t := by
  obtain ⟨u,bag,ex⟩ := literal r w ordinary
  obtain ⟨i,t,_,made⟩ := World.created u r.prototype ok.valid
  have copy := made
  obtain ⟨_,_,node,_,brand,_,kept⟩ := copy
  have fam := ok.family.trans (family g a yes)
  rw [fam] at node brand
  have full := World.append ex kept
  exact ⟨t,⟨live.1.site.resolved strict,u,v,i,bag,ok,made,brand,tested (live.keep full) node⟩,full⟩

def Rejected (strict : Bool) (r : Realm) (e : TypeErrorInfo) (g : Scenario)
    (a : Row) (w t : World S) :=
  TemporalBuiltin.Resolved strict w.heap r.root r.fn (site g).target ∧
    ∃ u, LiteralObject r w (arguments g a false) u ∧
      Refused (request g a false) (fault g.style) ∧ Caught r e u t (fault g.style)

theorem rejected (strict : Bool) (live : Live r e g w) (ok : Failure g a) :
    ∃ t, Rejected strict r e g a w t ∧ w.extendsHeap t := by
  obtain ⟨u,bag,ex⟩ := literal r w ok.fields
  obtain ⟨t,caught,kept⟩ := TemporalTypes.caught (live.keep ex).1 (fault g.style)
  exact ⟨t,⟨live.1.site.resolved strict,u,bag,ok.reason,caught⟩,World.append ex kept⟩

end JsProof.Test262.TemporalEraValidation
