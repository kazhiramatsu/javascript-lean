import Test262TemporalOptionalReadArg

/-!
Calls carry a resolved intrinsic and an evaluation trace. Static compare
performs two distinct conversions of the same object. The second reads
the heap resulting from the first. Each object result has a creation site.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOptional
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Fixture Site Realm Live Ready)
open TemporalTypes (Bag Part Stored Clean Made Access)
open GeneratorMeta (key V ascii)
open TemporalText (Bound Fresh)
open TemporalRecord (other)

open TemporalText (Returned)

variable {S : Type}

inductive Steps (r : Realm) (s : Site) (b : Option Fixture) (i j : ObjectId)
    (w : World S) (xs : Bag) (v : Payload) : ISO.Result → World S → Prop where
  | fromBag : s.op = .fromString → Argument r w s j xs v t →
      Steps r s b i j w xs v (.value ⟨v,.utc⟩) t
  | compare : s.op = .compare → Argument r w s j xs v u → Argument r u s j xs v t →
      ISO.compareEqual ⟨v,.utc⟩ ⟨v,.utc⟩ = some (.comparison 0) →
      Steps r s b i j w xs v (.comparison 0) t
  | method : s.op.proto = true → Receiver r s w i j u →
      w.internal i = some a → other b .bound = some a →
      Argument r u s j xs v z → Member s.family a v s.op out → Returned r z out t →
      Steps r s b i j w xs v out t

structure Call (strict : Bool) (r : Realm) (s : Site) (b : Option Fixture)
    (i j : ObjectId) (w : World S) (xs : Bag) (v : Payload) (out : ISO.Result)
    (t : World S) : Prop where
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn s.target
  invoked : Steps r s b i j w xs v out t
  produced : ∃ u, w.extendsHeap u ∧ Returned r u out t

variable {r : Realm} {s : Site} {b : Option Fixture}
  {w u t z : World S} {i j k : ObjectId} {xs : Bag} {v : Payload} {out : ISO.Result}
  {strict : Bool}

theorem call (strict : Bool) (live : Live r s w) (clean : Clean r w)
    (ok : permitted s = true) (ctx : Bound r w s b i)
    (binding : s.op.proto = true → TemporalInvalid.initialized s.family b = true)
    (held : Stored r xs j w) (cv : Converted s xs v) (value : Computed s b v out)
    (valid : out.valid = true) :
    ∃ t, Call strict r s b i j w xs v out t ∧ w.extendsHeap t := by
  have resolved := live.resolved strict
  cases value with
  | direct h =>
    obtain ⟨_,step,ext⟩ := argument held clean cv
    exact ⟨_,⟨resolved,.fromBag h step,w,World.unchanged _,.value (step.direct h)⟩,ext⟩
  | compare h =>
    obtain ⟨_,left,e⟩ := argument held clean cv
    obtain ⟨_,right,f⟩ := argument (held.preserved e) (clean.preserved e) cv
    exact ⟨_,⟨resolved,.compare h left right (ISO.comparison_iff.mpr ⟨rfl,rfl⟩),
      _,World.append e f,.sign (.inr (.inl rfl))⟩,World.append e f⟩
  | member proto bound step =>
    have init := binding proto
    obtain ⟨_,entry,e⟩ := receive j live ok (ctx.ready init) proto
    obtain ⟨z,read,f⟩ := argument (held.preserved e) (clean.preserved e) cv
    obtain ⟨_,result,g⟩ := TemporalText.returned r z (res := out) valid
    exact ⟨_,⟨resolved,.method proto entry ((TemporalRecord.slot ctx init).trans bound) bound read step result,
      _,World.append e f,result⟩,World.append (World.append e f) g⟩

end JsProof.Test262.TemporalOptional
