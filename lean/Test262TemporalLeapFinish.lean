import Test262TemporalLeapEntry

/-!
Keep the first conversion ahead of the second. Copy the competing operand
only after a successful first conversion. When it fails, the caught value is a
fresh object whose constructor resolves to the original RangeError.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLeap
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Leap
open TemporalInvalid (Site Realm Live Fixture Attempt Operand Ready Op)
open TemporalText (Expect Bound)
open GeneratorMeta (key V ascii)

open TemporalText (Fresh Returned)
open TemporalRecord (other)

inductive Copies (r : Realm) (w : World S) (v : ISO.Reading) (b : Option Fixture) :
    Attempt → World S → Prop where
  | direct : Copies r w v b .direct w
  | member : Fresh r w v z → Copies r w v b .receiver z
  | wrapped : Fresh r w v z → Copies r w v b .plainTimeBag z
  | first : Fresh r w v u → other b x = some p → Fresh r u ⟨p,.utc⟩ z →
      Copies r w v b (.compare true x) z
  | second : Fresh r w v z → Copies r w v b (.compare false x) z

inductive Finish (r : Realm) (s : Site) (b : Option Fixture) (w : World S) (src : Source)
    (x : Step) : Option Expect → World S → Prop where
  | error : Conversion (argument s) x.reject src none → TemporalInvalid.Caught r w z →
      Finish r s b w src x none z
  | result : Conversion (argument s) x.reject src (some v) →
      Copies r w v b x.call u → invoke s b x.call v = some a → a.valid = true →
      Returned r u a z → TemporalText.matchesAnswer none e a = true →
      Finish r s b w src x (some e) z

variable {S : Type} {r : Realm} {s : Site} {b : Option Fixture}
  {w u t z : World S} {i j : ObjectId} {src : Source} {arg : V} {x : Step} {strict : Bool}

theorem copies {a : Attempt} {v : ISO.Reading} {reject : Bool}
    (entry : Entered r s b w i arg reject a u) (valid : v.payload.valid = true) :
    ∃ z, Copies r u v b a z ∧ u.extendsHeap z := by
  obtain ⟨y,built,uy⟩ := TemporalText.fresh r u valid
  cases entry with
  | direct => exact ⟨_,.direct,World.unchanged _⟩
  | member => exact ⟨_,.member built,uy⟩
  | wrap => exact ⟨_,.wrapped built,uy⟩
  | @compare first x k m z _ _ ready hit _ =>
    cases first
    · exact ⟨_,.second built,uy⟩
    · obtain ⟨p,slot,_,present,_⟩ := ready
      obtain ⟨_,extra,yz⟩ := TemporalText.fresh r y (v := ⟨p,.utc⟩) present
      exact ⟨_,.first built (hit.symm.trans slot) extra,World.append uy yz⟩

theorem finish {expected : Option Expect} {answer : Option ISO.Result}
    (entry : Entered r s b w i arg x.reject x.call u) (live : Live r s u)
    (ok : Outcome s b src x expected answer) :
    ∃ t, Finish r s b u src x expected t ∧ u.extendsHeap t := by
  cases ok with
  | range why =>
    obtain ⟨_,caught,ext⟩ := TemporalInvalid.caught live
    exact ⟨_,.error why caught,ext⟩
  | normal converted hit valid matchesResult =>
    obtain ⟨y,copied,uy⟩ := copies entry converted.valid
    obtain ⟨_,returned,yz⟩ := TemporalText.returned r y valid
    exact ⟨_,.result converted copied hit valid returned matchesResult,World.append uy yz⟩

structure Call (strict : Bool) (r : Realm) (s : Site) (b : Option Fixture) (i : ObjectId)
    (src : Source) (arg : V) (x : Step) (w z : World S) : Prop where
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn s.target
  options : useReject s x = true
  done : ∃ u, Entered r s b w i arg x.reject x.call u ∧ Read (argument s) u src arg ∧
    Finish r s b u src x x.expect z

theorem call (strict : Bool) (live : Live r s w) (clean : TemporalTypes.Clean r w)
    (ctx : Bound r w s b i) (held : Held r w src arg) (ok : test s b src x = true) :
    ∃ t, Call strict r s b i src arg x w t ∧ w.extendsHeap t := by
  have h := checked ok
  obtain ⟨_,go,wu⟩ := enter arg live ctx h
  have read := (held.more wu).read (clean.preserved wu) (argument s)
  obtain ⟨_,answer⟩ := h.answer
  obtain ⟨_,result,ut⟩ := finish go (live.preserved wu) answer
  exact ⟨_,⟨live.resolved strict,h.option,_,go,read,result⟩,World.append wu ut⟩

end JsProof.Test262.TemporalLeap
