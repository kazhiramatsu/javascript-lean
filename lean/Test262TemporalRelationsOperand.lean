import Test262TemporalRelationsBindings

/-!
Evaluate both argument expressions before entering the static
method. A string contributes its primitive value at this stage. The
conversion phase parses it or copies the internal slots of an object.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelations
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii guarded unpack)
open TemporalInvalid (Realm Site Live Ready)
open ISO.Bounds (Stamp zoneNS)
open ZoneString (Zone)
open Relations (fields order zone same)
open TemporalStringSeries (Memory Ext)
open TopLevel (Goal Cell Env)
variable {S : Type} {r : Realm} {s : Signature} {f : Family} {i j k : ObjectId}
  {strict writable : Bool} {m n l u v : Memory S} {a b : Stamp} {x : String}
  {e h : Env} {ds : List Definition} {src : Source} {w t : World S} {q : Query}

inductive Available (r : Realm) (f : Family) (m : Memory S) (a : Stamp) : V → Prop
  | object {i : ObjectId} : Stored r f m a i → Available r f m a (.object i)
  | string {text : Text} : Decoded f text a → Suitable f a →
      Available r f m a (.primitive (.text text))

variable {arg : V} {op : Operand}

theorem Available.more (h : Available r f m a arg) (ext : Ext m n) : Available r f n a arg := by
  cases h with
  | object obj => exact .object (obj.more ext)
  | string text valid => exact .string text valid

inductive Evaluated (strict : Bool) (r : Realm) (f : Family) (e : Env)
    (m : Memory S) : Operand → Stamp → V → Memory S → Prop
  | lookup {id : String} {a : Stamp} {i : ObjectId} :
      e.read (.script strict) (key id) = some (.object i) →
      Stored r f m a i → Evaluated strict r f e m (.name id) a (.object i) m
  | fresh {src : Source} {a : Stamp} {i : ObjectId} {n : Memory S} :
      CreatedFrom strict r f src m a i n →
      Evaluated strict r f e m (.fresh src) a (.object i) n
  | text {raw : Text} {a : Stamp} :
      Evaluated strict r f e m (.string raw) a (.primitive (.text raw)) m

theorem evaluate (strict : Bool) (live : Home r s m.state)
    (env : Present r s.family writable ds e m) (ok : op.read s.family ds = some a) :
    ∃ arg n, Evaluated strict r s.family e m op a arg n ∧
      Available r s.family n a arg ∧ Ext m n := by
  cases op with
  | name id =>
    obtain ⟨i,bound,obj⟩ := env id a ok
    exact ⟨_,_,.lookup (bound.read _) obj,.object obj,Ext.refl m⟩
  | fresh src =>
    obtain ⟨i,n,done,ext⟩ := create strict live (src := src) ok
    exact ⟨_,_,.fresh done,.object done.allocated.slots,ext⟩
  | string raw =>
    obtain ⟨read,suit⟩ := decoded (value := raw) ok
    exact ⟨_,_,.text,.string read suit,Ext.refl _⟩

theorem receiver (ev : Evaluated strict r f e m op a arg n) (isObj : op.object = true) :
    ∃ i, arg = .object i ∧ Stored r f n a i := by
  cases ev with
  | lookup _ obj => exact ⟨_,rfl,obj⟩
  | fresh done => exact ⟨_,rfl,done.allocated.slots⟩
  | text => cases isObj

inductive Converted (r : Realm) (f : Family) (m : Memory S) (a : Stamp) :
    V → ObjectId → Memory S → Prop
  | slots {i j : ObjectId} {n : Memory S} : Stored r f m a i →
      Allocated r f m a j n → j ≠ i → Converted r f m a (.object i) j n
  | parse {x : Text} {j : ObjectId} {n : Memory S} : Decoded f x a →
      Allocated r f m a j n → Converted r f m a (.primitive (.text x)) j n

theorem convert (argOk : Available r f m a arg) :
    ∃ i n, Converted r f m a arg i n ∧ Allocated r f m a i n ∧ Ext m n := by
  cases argOk with
  | object obj =>
    obtain ⟨i,n,made,ext⟩ := allocate r m obj.value
    exact ⟨_,_,.slots obj made (made.distinct obj),made,ext⟩
  | string text valid =>
    obtain ⟨i,n,made,ext⟩ := allocate r m valid
    exact ⟨_,_,.parse text made,made,ext⟩

end JsProof.Test262.TemporalRelations
