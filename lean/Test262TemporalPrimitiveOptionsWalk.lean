import Test262TemporalPrimitiveOptionsSetup

/-!
The nested loop starts a fresh traversal of the same option array
for every year-month input. All descriptors used by subsequent reads
survive the fresh exceptions from the preceding row.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPrimitiveOptions
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word string endTest)
open TemporalTypes (TypeErrorInfo Global Clean Bag Stored Sample Attempt Context Available Walk)
open TemporalInvalid (Site New)
open TemporalTypes (wrong parameter)

variable {S : Type} {r : Realm} {e : TypeErrorInfo} {w t u : World S} {f : Family}
  {i j a : ObjectId} {b : Bag} {p : Program} {s : Site} {x : V} {l : List V}
  {z : Text} {o : Option ISO.Reading} {src : Source} {q : Plan} {d : Operand}
variable {g : Group}

inductive Rounds (strict : Bool) (r : Realm) (e : TypeErrorInfo) (s : Site) (i a : ObjectId)
    (l : List V) (w : World S) : Group → World S → Prop where
  | one {arg final} : Walk (Each strict r e s i arg) a l.length w 0 l final →
      Rounds strict r e s i a l w (.one arg) final
  | three {table xs field str slot first second final} :
      Reads w.heap table lengthKey (.primitive (.number (.ofNat 3))) →
      Reads w.heap table (indexKey 0) (.object field) →
      Walk (Each strict r e s i (.bag xs field)) a l.length w 0 l first →
      Reads first.heap table lengthKey (.primitive (.number (.ofNat 3))) →
      Reads first.heap table (indexKey 1) (text str) →
      Walk (Each strict r e s i (.formatted str)) a l.length first 0 l second →
      Reads second.heap table lengthKey (.primitive (.number (.ofNat 3))) →
      Reads second.heap table (indexKey 2) (.object slot) →
      Walk (Each strict r e s i (.existing slot)) a l.length second 0 l final →
      Reads final.heap table lengthKey (.primitive (.number (.ofNat 3))) →
      Rounds strict r e s i a l w (.three table xs field str slot) final

theorem rounds (strict : Bool) (ctx : Context r e s w i) (loaded : Loaded r s w g)
    (seen : Available w a l.length 0 l) (bad : l.all (wrong (parameter s)) = true) :
    ∃ t, Rounds strict r e s i a l w g t ∧ w.extendsHeap t := by
  cases loaded with
  | one valid =>
    obtain ⟨t,run,ext⟩ := each strict ctx valid seen bad
    exact ⟨_,.one run,ext⟩
  | three items x y z =>
    obtain ⟨count,slot⟩ := items.2 w (World.unchanged _)
    obtain ⟨first,one,grow⟩ := each strict ctx x seen bad
    obtain ⟨count',slot'⟩ := items.2 first grow
    obtain ⟨mid,two,more⟩ := each strict (ctx.preserved grow) (y.keep grow) (seen.later grow) bad
    have e := World.append grow more
    obtain ⟨count'',slot''⟩ := items.2 mid e
    obtain ⟨t,three,last⟩ := each strict (ctx.preserved e) (z.keep e) (seen.later e) bad
    have endOf := World.append e last
    exact ⟨t,.three count (slot 0 _ rfl) one count' (slot' 1 _ rfl) two
      count'' (slot'' 2 _ rfl) three (items.2 t endOf).1,endOf⟩

def Tests (r : Realm) (w : World S) (p : Program) (a : ObjectId) (l : List V) (t : World S) :=
  ∃ m, TemporalTypes.Evaluate w p.samples l m ∧ TemporalTypes.Literal r m l a t

theorem tests (r : Realm) (w : World S) (ok : check p = true) :
    ∃ a l t, Tests r w p a l t ∧ Available t a l.length 0 l ∧ w.extendsHeap t ∧
      l.all (wrong (parameter p.site)) = true := by
  obtain ⟨left,bad⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,bound⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp left).2
  let vs := TemporalTypes.realize w.symbol p.samples
  have small : vs.length ≤ Arrays.maxLength := by
    unfold vs
    rw [TemporalTypes.size]
    exact bound
  obtain ⟨u,made,ext⟩ := TemporalTypes.evaluate w p.samples
  obtain ⟨a,t,arr,seen,more⟩ := TemporalTypes.literal r u small
  exact ⟨a,vs,t,⟨u,made,arr⟩,seen,World.append ext more,(TemporalTypes.rejected ..).trans bad⟩

end JsProof.Test262.TemporalPrimitiveOptions
