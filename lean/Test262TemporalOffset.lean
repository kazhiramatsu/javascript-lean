import Test262TemporalOffsetRun

/-!
A successful replay must visit every source entry of both arrays
in order, finish the expected calls, and run the failed attempts on
the heap left by the normal calls. No intermediate reset is allowed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalOffset
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Fixture Ready Live)

variable {S : Type} {r : Realm} {w t : World S} {p : Program}
  {i a : ObjectId} {strict helpers : Bool}

def Executed (strict : Bool) (p : Program) (r : Realm) (w t : World S) : Prop :=
  ∃ i a j b x y u v z,
    TemporalInvalid.Setup r w p.binding i x ∧
    ArrayLiteral r x p.normal a y ∧
    Walk (Successful strict r p i) a p.normal.length y 0 p.normal u ∧
    ArrayLiteral r u p.exceptional b v ∧ Between r p i v j z ∧
    Walk (Failing strict r p j) b p.exceptional.length z 0 p.exceptional t ∧
    w.extendsHeap t

def Verified (helpers strict : Bool) (p : Program) : Prop :=
  Checked helpers p ∧ ∀ (S : Type) (r : Realm) (w : World S),
    Live r p.action.site w → ∃ t, Executed strict p r w t

theorem verified (ok : check helpers p = true) (strict : Bool) : Verified helpers strict p := by
  have h := checked ok
  refine ⟨h,?_⟩
  intro S r w live
  obtain ⟨i,x,build,s,wx⟩ := TemporalText.stored (p := p.good) r w h.prepared
  obtain ⟨a,y,arr,ready,xy⟩ := literal r x h.limit
  have wy := World.append wx xy
  obtain ⟨u,first,yu⟩ := early strict (live.preserved wy) h (s.preserved xy) ready
  obtain ⟨b,v,other,data,uv⟩ := literal r u h.limit'
  have yv := World.append yu uv
  obtain ⟨j,z,decl,shared,vz⟩ := between h (s.preserved (World.append xy yv))
  have wz := World.append wy (World.append yv vz)
  have last : Available z b p.exceptional.length 0 p.exceptional :=
    ⟨data.1,fun _ e => data.2 _ (World.append vz e)⟩
  obtain ⟨t,second,zt⟩ := late strict (live.preserved wz) h shared last
  exact ⟨_,i,a,j,b,x,y,u,v,z,build,arr,first,other,decl,second,World.append wz zt⟩

theorem realized (h : Verified helpers strict p) :
    ∃ r, ∃ w t : World Unit, Live r p.action.site w ∧ Executed strict p r w t := by
  have live := TemporalInvalid.Example.live p.action.site
  obtain ⟨t,done⟩ := h.2 _ _ _ live
  exact ⟨_,_,_,live,done⟩

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified helpers strict p

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check helpers p = true) (strict : Bool) : Pass helpers strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalOffset
