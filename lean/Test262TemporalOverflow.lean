import Test262TemporalOverflowRead
import Test262TemporalOverflowMethod

/-!
Two independent arrays produce a Cartesian product of calls. A proof
requires nonempty arrays, success up to GetTemporalOverflowOption and
a new RangeError in the original Realm for every pair. The input bytes
must parse in full under each enabled Script mode.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOverflow
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalTypes (Part Stored Clean)
open TemporalConstruct (Input)
open TemporalTypes (Bag Access)
open TemporalDefault (Amount Slot Allocated)
open Values (Number Text)

variable {S : Type} {r : Realm} {w u v t : World S} {i j : ObjectId} {s : Site} {x : Text}

variable {p : Program} {strict : Bool} {xs : List Text} {inputs : List Item} {f : Family}

def Factory (strict : Bool) (r : Realm) (w : World S)
    (f : Family) (inputs : List Item) (xs : List Text) (t : World S) :=
  ∃ ys u v z b a, Evaluate r w inputs ys u ∧
    TemporalTypes.Literal r u ys b v ∧ TemporalOffset.ArrayLiteral r v xs a z ∧
    TemporalTypes.Walk (nested strict r f a xs) b ys.length z 0 ys t

theorem factory (strict : Bool) (env : Env r ⟨f,.fromString⟩ w)
    (ok : (Target.factory f inputs).valid = true) (small : xs.length ≤ Arrays.maxLength)
    (bad : xs.all rejected = true) :
    ∃ t, Factory strict r w f inputs xs t ∧ w.extendsHeap t := by
  rw [Target.valid,Bool.and_eq_true,bounded,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨ys,u,made,held,len,wu⟩ := evaluate r w ok.2
  have fit : ys.length ≤ Arrays.maxLength := len.symm ▸ ok.1.1
  obtain ⟨b,v,first,available,uv⟩ := TemporalTypes.literal r u fit
  obtain ⟨a,z,second,array,vz⟩ := TemporalOffset.literal r v small
  have uz := World.append uv vz
  have wz := World.append wu uz
  obtain ⟨_,calls,zt⟩ := nest strict (env.later wz) (available.later vz)
    (held.later uz) ok.2 array bad
  exact ⟨_,⟨ys,u,v,z,b,a,made,first,second,calls⟩,World.append wz zt⟩

structure Checked (p : Program) : Prop where
  listed : p.target.site.target.Listed
  valid : p.target.valid = true
  small : p.options.length ≤ Arrays.maxLength
  hasInputs : p.options.isEmpty = false
  failed : p.options.all rejected = true

theorem checked (ok : check p = true) : Checked p := by
  simp only [check,bounded,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
  obtain ⟨⟨⟨listed,valid⟩,small,yes⟩,bad⟩ := ok
  exact ⟨TemporalBuiltin.listed listed,valid,small,yes,bad⟩

def Executed (strict : Bool) (r : Realm) (w : World S) (xs : List Text)
    (t : World S) : Target → Prop
  | .method b d op a => Method strict r w b d op a xs t
  | .factory f items => Factory strict r w f items xs t

def Verified (strict : Bool) (p : Program) :=
  Checked p ∧ ∀ (S : Type) (r : Realm) (w : World S), Env r p.target.site w →
    ∃ t, Executed strict r w p.options t p.target ∧ w.extendsHeap t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  have h := checked ok
  refine ⟨h,?_⟩
  intro S r w env
  have valid := h.valid
  cases eq : p.target <;> rw [eq] at valid env
  · exact method strict env valid h.small h.failed
  · exact factory strict env valid h.small h.failed

theorem realized (h : Verified strict p) :
    ∃ r, ∃ w t : World Unit, Env r p.target.site w ∧ Executed strict r w p.options t p.target := by
  have env : Env TemporalInvalid.Example.realm p.target.site
      (TemporalInvalid.Example.world p.target.site) :=
    ⟨TemporalInvalid.Example.live _,⟨{},rfl,rfl,fun _ => rfl⟩,⟨{},rfl,rfl,fun _ => rfl⟩⟩
  obtain ⟨_,body,_⟩ := h.2 _ _ _ env
  exact ⟨_,_,_,env,body⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalOverflow
