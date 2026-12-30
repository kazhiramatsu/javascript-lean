import Test262TemporalRoundGuardData
import Test262TemporalInstance

/-!
Each realm supplies distinct RangeError and TypeError constructors and
a separate from method. Read both through the same constructor object
used for rounding and any subsequent instanceof assertion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRoundGuard
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Live Ready)
open TemporalTypes (Global TypeErrorInfo Fault)
open TemporalPrecision (Bag Pristine Seen)
open TemporalRound (Point Held Created)
open Objects.Temporal.RoundGuard (Fields Settings Decision Problem Edge)
open Objects.Temporal.Options (Measure Field)
open TemporalTransfer (Bound bound)
variable {S : Type} {r : Realm} {e : TypeErrorInfo} {f : Family}
  {w t u z : World S} {p : Point} {i j fn : ObjectId} {strict : Bool}
  {a : Source} {b : Bag} {q : Query} {o : Fields} {s : Settings}

structure Home (r : Realm) (e : TypeErrorInfo) (fn : ObjectId) (f : Family) (w : World S) : Prop where
  ready : Global r e (site f) w
  clean : Pristine r fn w
  ctor : r.calls r.ctor = true
  fromText : ∃ j, TemporalBuiltin.ValueSlot w.heap r.ctor "from" j ∧ r.calls j = true

theorem Home.keep (live : Home r e fn f w) (ext : w.extendsHeap t) : Home r e fn f t := by
  obtain ⟨j,read,callable⟩ := live.fromText
  exact ⟨live.ready.preserved ext,live.clean.more ext,live.ctor,j,TemporalBrand.keeps ext read,callable⟩

namespace Initial
open TemporalInvalid.Example (box)

def realm : Realm := { TemporalDurationReject.Example.realm with
  calls := fun i => i == 3 || i == 5 || i == 7 || i == 9 || i == 12 }

def ctor := (TemporalBuiltin.Example.owner 4).put (key "from") (.data (.object 12) true false true)

def world (f : Family) : World Unit :=
  ⟨⟨[box f.name 3,{}, {},ctor,box "round" 5,{},box "constructor" 7,{},box "constructor" 9,{},
    {prototype := some 1},{prototype := some 1},{}],()⟩,fun _ => none,0⟩

theorem possible (f : Family) : Home realm ⟨8,9⟩ 11 f (world f) :=
  ⟨⟨⟨⟨box _ _,rfl,Object.own_put _ _ _⟩,⟨ctor,rfl,rfl⟩,
    ⟨box _ _,rfl,Object.own_put _ _ _⟩,rfl,⟨box _ _,rfl,Object.own_put _ _ _⟩⟩,
    ⟨box _ _,rfl,Object.own_put _ _ _⟩,by decide⟩,
   ⟨⟨{},rfl,rfl,fun _ => rfl⟩,⟨{prototype := some 1},rfl,rfl,fun _ => rfl⟩⟩,
   rfl,12,⟨ctor,rfl,Object.own_put _ _ _⟩,rfl⟩

end Initial

inductive Selected (strict : Bool) (r : Realm) (w : World S) : Source → Point → Prop
  | constructed {input : Input} {p : Point} :
      TemporalBuiltin.Resolved strict w.heap r.root r.ctor (.ctor input.family.name) →
      r.calls r.ctor = true → TemporalRound.Converted input p →
      Selected strict r w (.ctor input) p
  | fromText {source : Text} {f : Family} {j : ObjectId} {d : ISO.Reading} :
      TemporalBuiltin.Resolved strict w.heap r.root j (.method f.name false "from") →
      r.calls j = true → (f = .time ∨ f = .instant) → ISO.Parsed f source d →
      Selected strict r w (.fromText f source) ⟨d.payload,0⟩

theorem select (strict : Bool) (live : Home r e fn a.family w) (ok : a.point = some p) :
    Selected strict r w a p ∧ p.payload.family = a.family ∧ p.payload.valid = true := by
  cases a with
  | ctor input =>
    have h := TemporalRound.converted (x := input) ok
    exact ⟨.constructed (TemporalBuiltin.resolved strict (.ctor live.ready.site.first)) live.ctor h,
      h.family,h.valid⟩
  | fromText f source =>
    obtain ⟨j,read,callable⟩ := live.fromText
    rw [Source.point] at ok
    obtain ⟨_,permitted,tail⟩ := GeneratorMeta.unpack ok
    obtain ⟨d,hit,done⟩ := GeneratorMeta.unpack tail
    cases done
    have valid : f = .time ∨ f = .instant := by
      by_cases pass : f = .time ∨ f = .instant
      · exact pass
      rw [guard,ite_eq_right pass] at permitted
      cases permitted
    have fact := ISO.parsed hit
    exact ⟨.fromText (TemporalBuiltin.resolved strict (.method live.ready.site.first read))
      callable valid fact,fact.brand,fact.valid⟩

end JsProof.Test262.TemporalRoundGuard
