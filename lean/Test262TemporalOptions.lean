import Test262TemporalOptionsInvoke

/-!
Each invocation must throw at the option supplied by the source.
The array and both constructed operands survive all preceding reads.
Every iteration allocates a new error whose constructor is checked in
the originating Realm. No downstream success is treated as an error.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalOptions
open Objects Objects.Temporal
open Objects.Temporal.Options (Field Kind Step Group First Decision)
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open Values (Text)

variable {S : Type} {r : Realm} {w t : World S} {i j : ObjectId} {p : Program}
  {q : Request} {x : Text} {strict : Bool}

inductive Body (strict : Bool) (r : Realm) (p : Program) (i j : ObjectId) (w : World S) :
    ValuesSource → World S → Prop where
  | one {x : Text} {u} : Invoke strict r p i j x w u → Body strict r p i j w (.once x) u
  | loop {xs a u v} : TemporalOffset.ArrayLiteral r w xs a u →
      TemporalOffset.Walk (Invoke strict r p i j) a xs.length u 0 xs v →
      Body strict r p i j w (.array xs) v

theorem run (strict : Bool) (pre : Context r w p i j) (h : Checked p) :
    ∃ t, Body strict r p i j w p.source t ∧ w.extendsHeap t := by
  have data := h.data
  cases eq : p.source with
  | once x =>
    rw [eq] at data
    obtain ⟨_,call,kept⟩ := invoke strict pre h (x := x) data
    exact ⟨_,.one call,kept⟩
  | array xs =>
    rw [eq,CheckedValues] at data
    obtain ⟨a,u,made,ready,wu⟩ := TemporalOffset.literal r w data.1
    have each : ∀ y v, u.extendsHeap v → rejected p y = true →
        ∃ t, Invoke strict r p i j y v t ∧ v.extendsHeap t := by
      intro y v e ok
      exact invoke strict (pre.preserved (World.append wu e)) h ok
    obtain ⟨_,done,ut⟩ := TemporalOffset.walk _ _ ready each data.2.2
    exact ⟨_,.loop made done,World.append wu ut⟩

def Executed (strict : Bool) (r : Realm) (p : Program) (w t : World S) :=
  ∃ i j u, Setup r w p i j u ∧ Context r u p i j ∧
    Body strict r p i j u p.source t ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  Checked p ∧ ∀ (S : Type) (r : Realm) (w : World S),
    Live r p.site w → Clean r w → ∃ t, Executed strict r p w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  have h := checked ok
  refine ⟨h,?_⟩
  intro S r w live clean
  obtain ⟨i,j,u,ready,pair,wu⟩ := setup r w h
  have ctx : Context r u p i j := ⟨live.preserved wu,clean.preserved wu,pair⟩
  obtain ⟨_,body,ut⟩ := run strict ctx h
  exact ⟨_,i,j,u,ready,ctx,body,World.append wu ut⟩

theorem realized (h : Verified strict p) :
    ∃ r, ∃ w t : World Unit, Live r p.site w ∧ Clean r w ∧ Executed strict r p w t := by
  have pre := TemporalInvalid.Example.live p.site
  have clean : Clean TemporalInvalid.Example.realm (TemporalInvalid.Example.world p.site) :=
    ⟨{},rfl,rfl,fun _ => rfl⟩
  obtain ⟨_,done⟩ := h.2 _ _ _ pre clean
  exact ⟨_,_,_,pre,clean,done⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalOptions
