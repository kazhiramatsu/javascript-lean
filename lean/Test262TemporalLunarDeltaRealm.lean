import Test262TemporalLunarDeltaModel

/-!
The difference-method realm also needs the static Duration.from
operation. Keep the duration and calendar prototypes distinct and
construct a world with a separate callable for this method.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarDelta
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open Objects.Temporal.Civil.Shift (Amount)
open Objects.Temporal.Options (Measure)
open TemporalMerge (Params)
open TemporalDistance (Host)
open TemporalBoundary (Span NewSpan newSpan)

structure Live (r : Host) (method : ObjectId) (p : Params) {S : Type} (w : World S) : Prop where
  methods : TemporalDistance.Live r p w
  fromDuration : TemporalBuiltin.ValueSlot w.heap r.duration "from" method
  callable : r.calls method = true

variable {S : Type} {w t : World S} {r : Host} {p : Params} {fn : ObjectId}

theorem Live.keep (live : Live r fn p w) (ex : w.extendsHeap t) : Live r fn p t :=
  ⟨live.methods.keep ex,TemporalBrand.keeps ex live.fromDuration,live.callable⟩

theorem Live.resolve (live : Live r fn p w) (strict : Bool) :
    TemporalBuiltin.Resolved strict w.heap r.root fn (.method "Duration" false "from") :=
  TemporalBuiltin.resolved strict (.method live.methods.before.first live.fromDuration)

namespace Sample
open TemporalInvalid.Example (box)
open TemporalMerge.Example (ctor)

def realm : Host :=
  ⟨⟨⟨⟨⟨⟨0,1,2,3,fun _ => 4,5,fun i => i == 3 || i == 5 || i == 7 || i == 9 ||
    i == 10 || i == 11 || i == 12 || i == 13 || i == 15 || i == 16 || i == 17 || i == 18 || i == 20 ||
    i == 21 || i == 22 || i == 23 || i == 24 || i == 25 || i == 26⟩,
    6,7⟩,⟨8,9⟩,10⟩,11,12⟩,13,14,15,16,17,18,19,20⟩,21,22⟩

def prototype :=
  let p := (TemporalBoundary.Example.prototype.put (GeneratorMeta.key "until") (.data (.object 21) true false true)).put
    (GeneratorMeta.key "since") (.data (.object 22) true false true)
  let m := p.put (GeneratorMeta.key "withCalendar") (.data (.object 23) true false true)
  (m.put (GeneratorMeta.key "year") (TemporalGetter.field 24)).put (GeneratorMeta.key "monthCode") (TemporalGetter.field 25)

def root (p : Params) :=
  (box "Duration" 13).put (GeneratorMeta.key p.kind.family.name) (.data (.object 3) true false true)

def arrayProto : Object :=
  ({prototype := some 1} : Object).put (.symbol 2) (.data (.object 18) true false true)

def durationCtor := (TemporalBuiltin.Example.owner 14).put (GeneratorMeta.key "from")
  (.data (.object 26) true false true)

def world (p : Params) : World Unit :=
  ⟨⟨[root p,{},arrayProto,ctor,prototype,{},box "constructor" 7,{},box "constructor" 9,{},{},{},{},
      durationCtor,box "negated" 15,{},{},{},{},box "next" 20,{},{},{},{},{},{},{}],()⟩,fun _ => none,0⟩

theorem live (p : Params) : Live realm 26 p (world p) := by
  refine ⟨?_,⟨durationCtor,rfl,Object.own_put _ _ _⟩,rfl⟩
  refine ⟨?_,⟨{},rfl,rfl,fun _ => rfl⟩,fun since => ?_⟩
  case refine_2 => cases since <;> exact ⟨⟨prototype,rfl,rfl⟩,rfl⟩
  refine ⟨⟨⟨⟨{},rfl,rfl,fun _ => rfl⟩,⟨⟨?_,?_,?_,rfl,?_⟩,?_,by decide⟩,?_,rfl⟩,
    ⟨⟨prototype,rfl,rfl⟩,rfl⟩,⟨⟨prototype,rfl,rfl⟩,rfl⟩⟩,?_,?_,?_,?_,⟨rfl,rfl⟩,?_⟩
  · exact ⟨root p,rfl,Object.own_put _ _ _⟩
  · exact ⟨ctor,rfl,rfl⟩
  · exact ⟨prototype,rfl,rfl⟩
  · exact ⟨box _ _,rfl,Object.own_put _ _ _⟩
  · exact ⟨box _ _,rfl,Object.own_put _ _ _⟩
  · exact ⟨ctor,rfl,Object.own_put _ _ _⟩
  · refine ⟨root p,rfl,?_⟩
    obtain ⟨s,k⟩ := p
    cases k <;> rfl
  · exact ⟨durationCtor,rfl,rfl⟩
  · exact ⟨box _ _,rfl,Object.own_put _ _ _⟩
  · change (14 : Nat) ≠ 4
    decide
  · intro sub
    cases sub <;> exact ⟨⟨prototype,rfl,rfl⟩,rfl⟩
end Sample

end JsProof.Test262.TemporalLunarDelta
