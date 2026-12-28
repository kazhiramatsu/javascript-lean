import Test262TemporalLimitsRun

/-!
Run both dense literals against the same receiver. Each evaluation
checks every pull in order. The second loop starts in the exact world
left by the first. A live example witnesses the initial assumptions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalLimits
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Fixture Ready Live)

open Values (Text)
open TemporalInvalid (Attempt)
open ISO.Bounds (Stamp Policy Verdict Answer Reason)

variable {s : Site} {b : Option Fixture} {a : Attempt} {v : Stamp} {o : Verdict}
  {x : Text} {success : Bool} {p : Program}
open TemporalText (Bound)
open TemporalInvalid (Caught BeforeString)
variable {S : Type} {r : Realm} {w t : World S} {i : ObjectId} {strict : Bool}
open TemporalOffset (ArrayLiteral Walk)

def Executed (strict : Bool) (p : Program) (r : Realm) (w t : World S) : Prop :=
  ∃ i a j u y z m, TemporalInvalid.Setup r w p.binding i u ∧
    ArrayLiteral r u p.valid a y ∧
    Walk (Body strict r p.site p.binding i true p.calls) a p.valid.length y 0 p.valid z ∧
    ArrayLiteral r z p.invalid j m ∧
    Walk (Body strict r p.site p.binding i false p.assertions) j p.invalid.length m 0 p.invalid t ∧
    w.extendsHeap t

def Verified (strict : Bool) (p : Program) : Prop :=
  Checked p ∧ ∀ (S : Type) (r : Realm) (w : World S),
    Live r p.site w → ∃ t, Executed strict p r w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  have h := checked ok
  refine ⟨h,?_⟩
  intro S r w live
  obtain ⟨i,u,build,stored,wu⟩ := TemporalText.bound r w h.prepared
  obtain ⟨a,y,arr,items,uy⟩ := TemporalOffset.literal r u h.good.limit
  have wy := World.append wu uy
  obtain ⟨z,first,yz⟩ := loop strict (live.preserved wy) (stored.preserved uy) items h.good
  obtain ⟨j,m,last,data,zm⟩ := TemporalOffset.literal r z h.bad.limit
  have um := World.append uy (World.append yz zm)
  have wm := World.append wu um
  obtain ⟨t,second,mt⟩ := loop strict (live.preserved wm) (stored.preserved um) data h.bad
  exact ⟨_,i,a,j,u,y,z,m,build,arr,first,last,second,World.append wm mt⟩

theorem realized (h : Verified strict p) :
    ∃ r, ∃ w t : World Unit, Live r p.site w ∧ Executed strict p r w t := by
  have live := TemporalInvalid.Example.live p.site
  obtain ⟨t,done⟩ := h.2 _ _ _ live
  exact ⟨_,_,_,live,done⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalLimits
