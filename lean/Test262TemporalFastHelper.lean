import ObjectTemporalFastProject
import Test262TemporalLeap
import ObjectTemporalRangeResult
import ObjectTemporalExactDifference

/-!
Reconstruct the three pinned temporalHelpers.js inputs and define the observed
properties before passing the argument to the callback. The helper calls the
callback with just one argument, including when two parameters are declared.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFast
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Fast
open TemporalInvalid (Site Realm Live Ready)
open TemporalText (Expect)
open GeneratorMeta (key V ascii)

inductive Helper where
  | split | epoch | midnight
  deriving Repr, DecidableEq, Lean.ToExpr

def Helper.name : Helper → String
  | .split => "checkPlainDateTimeConversionFastPath"
  | .epoch => "checkToTemporalInstantFastPath"
  | .midnight => "checkToTemporalPlainDateTimeFastPath"

def Helper.input : Helper → Input
  | .split => ⟨.dateTime,[.integer 2000,.integer 5,.integer 2,.integer 12,.integer 34,
      .integer 56,.integer 987,.integer 654,.integer 321,.text (ascii "iso8601")]⟩
  | .epoch => ⟨.zonedDateTime,[.big 1000000000987654321,.text (ascii "UTC")]⟩
  | .midnight => ⟨.date,[.integer 2000,.integer 5,.integer 2,.text (ascii "iso8601")]⟩

def Helper.keys : Helper → List Key
  | .epoch => [key "toString"]
  | .split | .midnight =>
    ["year","month","monthCode","day","hour","minute","second","millisecond",
      "microsecond","nanosecond","calendar"].map key

theorem Helper.unique (h : Helper) : h.keys.Nodup := by cases h <;> decide

structure Gift where
  helper : Helper
  source : Payload
  argument : Payload

def Helper.give (h : Helper) (f : Family) : Option Gift := do
  let x ← h.input.evaluate
  let y ← project f x
  guard y.valid
  return ⟨h,x,y⟩

structure Given (h : Helper) (f : Family) (v : Gift) : Prop where
  same : v.helper = h
  constructed : h.input.Valid v.source
  conversion : Projection f v.source v.argument
  projection : project f v.source = some v.argument
  safe : v.argument.valid = true

theorem given {h : Helper} {f : Family} {v : Gift} (hit : h.give f = some v) : Given h f v := by
  unfold Helper.give at hit
  obtain ⟨_,ctor,hit⟩ := Exact.next hit
  obtain ⟨_,conv,hit⟩ := Exact.next hit
  obtain ⟨_,ok,hit⟩ := Exact.next hit
  cases hit
  exact ⟨rfl,TemporalConstruct.valid ctor,projected conv,conv,GeneratorMeta.guarded ok⟩

def NoReads (w : World S) (f : Family) (v : Gift) (i : ObjectId) :=
  Guarded v.helper.keys w i v.source ∧ extract w f i = some v.argument

theorem Given.available {h : Helper} {f : Family} {v : Gift} {proto i : ObjectId}
    {w u t : World S} (ok : Given h f v)
    (p : Prepared proto v.helper.keys w i v.source u) (more : u.extendsHeap t) :
    NoReads t f v i := by
  have g := p.after more
  exact ⟨g,(g.selects f).trans ok.projection⟩

end JsProof.Test262.TemporalFast
