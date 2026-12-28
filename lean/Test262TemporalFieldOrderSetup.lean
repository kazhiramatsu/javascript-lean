import Test262TemporalFieldOrderCheck

/-!
Resolve the callee before evaluating the literal argument. A
prototype call checks the original receiver after argument evaluation.
A static call uses the constructor object and needs no receiver check.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFieldOrder
open Objects Objects.Temporal
open Objects.Temporal.Observed
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open Objects.Temporal.Options (Field Step Group Measure ascii)
open Values (Number Text)

open TemporalTypes (Clean Stored)
variable {S : Type} {w u z : World S} {r : Realm} {x i j : ObjectId}
  {o : Origin} {p : Program}

inductive Created (r : Realm) (w : World S) : Origin → ObjectId → World S → Prop where
  | factory (f) : Created r w (.factory f) r.ctor w
  | instanceOf {entry : Fixture} {x t} : TemporalInvalid.New r w entry.input x t →
      Ready r t entry.input.family x → Created r w (.update entry) x t

theorem create (r : Realm) (w : World S) (ok : o.ok = true) :
    ∃ x t, Created r w o x t ∧ w.extendsHeap t := by
  cases o with
  | factory f => exact ⟨_,_,.factory f,World.unchanged _⟩
  | update entry =>
    obtain ⟨x,t,made,ready,later⟩ := TemporalInvalid.new_value r w
      (f := entry.input.family) (x := entry.input) ok
    exact ⟨x,t,.instanceOf made ready,later⟩

def Receiver (r : Realm) (w : World S) (o : Origin) (x : ObjectId) :=
  if o.site.op.proto then TemporalInvalid.MemberLookup r o.site w x else x = r.ctor

theorem Created.receiver (h : Created r w o x u) (live : Live r o.site u) : Receiver r u o x := by
  cases h with
  | factory => exact rfl
  | instanceOf _ ready => exact ready.method live rfl

def Entered (w : World S) (o : Origin) (x j i : ObjectId) :=
  o.site.op.proto = true → TemporalInvalid.Enters o.site w x [.object j,.object i]

theorem Created.entered (h : Created r w o x u) (e : u.extendsHeap z) (j i : ObjectId) :
    Entered z o x j i := by
  intro member
  cases h with
  | factory => cases member
  | instanceOf _ ready => exact TemporalInvalid.enters (ready.preserved e) _

structure Invoke (strict : Bool) (r : Realm) (p : Program) (w u z : World S)
    (x j i : ObjectId) : Prop where
  created : Created r w p.origin x u
  callee : TemporalBuiltin.Resolved strict u.heap r.root r.fn p.site.target
  base : Receiver r u p.origin x
  argument : TemporalTypes.Made r u p.argument j z
  entered : Entered z p.origin x j i
  stored : Stored r p.argument j z
  prepared : Access z j p.argument p.order

theorem invoke (strict : Bool) (i : ObjectId) (h : Checked p)
    (pre : Live r p.site w) (clean : Clean r w) :
    ∃ x j u z, Invoke strict r p w u z x j i ∧ w.extendsHeap z := by
  obtain ⟨x,u,created,wu⟩ := create r w h.ready
  have live := pre.preserved wu
  obtain ⟨j,z,made,stored,uz⟩ := TemporalTypes.made r u p.argument
  have wz := World.append wu uz
  exact ⟨x,j,u,z,⟨created,live.resolved strict,created.receiver live,made,
    created.entered uz j i,stored,reads stored (clean.preserved wz) h.fields⟩,wz⟩

end JsProof.Test262.TemporalFieldOrder
