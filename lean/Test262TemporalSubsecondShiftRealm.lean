import Test262TemporalSubsecondShiftCheck

/-!
A single intrinsic table exposes both the receiver operation and Duration.from. Include the two immutable Number constants and the inherited epoch getter.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSubsecondShift
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.SubsecondShift
open TemporalInvalid (Realm Site Live)
open TemporalDurationString (Ambient Expect agree Observed Stored Make allocate make_duration)
open TemporalDurationTables (site)
open TemporalTypes (Bag Part Clean durationKeys)
open TemporalBuiltin (Resolved resolved ValueSlot PrototypeSlot)
open GeneratorMeta (V key ascii)
open IntrinsicOwn (HasSlot)
variable {S : Type} {w t u v z : World S} {i j k l : ObjectId} {f : Family}
  {sub strict : Bool} {x y : Payload} {d : Duration} {big : Nat} {a : Term}

structure Env where
  base : Realm
  ctor : ObjectId
  fromFn : ObjectId
  number : ObjectId

def name (neg : Bool) := if neg then "MIN_SAFE_INTEGER" else "MAX_SAFE_INTEGER"
def safeValue (neg : Bool) : V := .primitive (.number (.ofInt (Rounding.orient neg maximum)))

structure Context (e : Env) (f : Family) (sub : Bool) (w : World S) : Prop where
  main : Ambient e.base (site f sub) w
  constructor : e.base.calls e.base.ctor = true
  duration : ValueSlot w.heap e.base.root "Duration" e.ctor
  prototype : PrototypeSlot w.heap e.ctor (e.base.prototype .duration)
  factory : ValueSlot w.heap e.ctor "from" e.fromFn
  calls : e.base.calls e.fromFn = true
  clean : Clean e.base w
  numbers : ∀ neg, HasSlot w.heap e.number (key (name neg)) (.data (safeValue neg) false false false)

variable {e : Env}

theorem Context.keep (c : Context e f sub w) (ext : w.extendsHeap t) : Context e f sub t :=
  ⟨c.main.keep ext,c.constructor,TemporalBrand.keeps ext c.duration,
    TemporalBrand.keeps ext c.prototype,TemporalBrand.keeps ext c.factory,c.calls,
    c.clean.preserved ext,fun neg => TemporalBrand.keeps ext (c.numbers neg)⟩

namespace Example
open TemporalInvalid.Example (box ctor)
open TemporalDurationString.Example (proto base method)

def numeric :=
  (Object.put {} (key (name false)) (.data (safeValue false) false false false)).put
    (key (name true)) (.data (safeValue true) false false false)

def owner :=
  (TemporalBuiltin.Example.owner 9).put (key "from") (.data (.object 11) true false true)

def root (f : Family) :=
  (box "Duration" 10).put (key f.name) (.data (.object 3) true false true)

def env (s : Site) : Env :=
  ⟨{TemporalDurationString.Example.realm s with calls := fun i => [3,5,7,8,10,11].contains i},
    10,11,12⟩

def world (s : Site) : World Unit :=
  ⟨⟨[root s.family,{},{},ctor s,base s,{},box "constructor" 7,{},{},{},owner,{},numeric],
    ()⟩,fun _ => none,0⟩

theorem ambient (s : Site) (member : s.op.proto = true) : Ambient (env s).base s (world s) := by
  have slot : (env s).base.prototype s.family = 4 := by
    change proto s _ = 4
    rw [proto,ite_eq_left rfl]
  refine ⟨⟨⟨root _,rfl,Object.own_put _ _ _⟩,⟨ctor s,rfl,?_⟩,?_,rfl,
    ⟨box _ _,rfl,Object.own_put _ _ _⟩⟩,?_⟩
  · rw [slot,ctor,member]
    rfl
  · rw [TemporalInvalid.holder,member,slot]
    exact ⟨base s,rfl,method s⟩
  · intro enabled
    rw [slot]
    refine ⟨8,rfl,base s,rfl,?_⟩
    unfold TemporalDurationString.epochFamily at enabled
    rw [base,ite_eq_left enabled,Object.own_put]

theorem context (ok : allowed f = true) (sub : Bool) :
    Context (env (site f sub)) f sub (world (site f sub)) := by
  have different : key "Duration" ≠ key f.name := by cases f <;> first | decide | cases ok
  have apart : Family.duration ≠ f := by cases f <;> first | decide | cases ok
  refine ⟨ambient _ (by cases sub <;> rfl),rfl,⟨root f,rfl,?_⟩,⟨owner,rfl,?_⟩,
    ⟨owner,rfl,Object.own_put _ _ _⟩,rfl,⟨{},rfl,rfl,fun _ => rfl⟩,?_⟩
  · rw [root,Object.own_put_other _ different]
    exact Object.own_put _ _ _
  · change owner.own (key "prototype") = some (.data (.object (proto (site f sub) .duration)) false false false)
    rw [owner,Object.own_put_other _ (show key "prototype" ≠ key "from" by decide)]
    have slot : proto (site f sub) .duration = 9 := ite_eq_right apart
    rw [slot]
    rfl
  · intro neg
    exact ⟨numeric,rfl,by cases neg <;> rfl⟩

end Example

end JsProof.Test262.TemporalSubsecondShift
