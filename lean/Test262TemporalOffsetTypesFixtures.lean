import Test262TemporalOffsetTypesRealm

/-!
The relative comparison uses two distinct durations. Other relative
methods reuse one receiver. Zoned comparison carries its original
BigInt epoch through the copy preceding a bad second argument.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOffsetTypes
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method Action)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Global Caught Fault Part)
open TemporalCalendar (Sample Make)
open TemporalRound (Held Created Point)
open GeneratorMeta (V key ascii)
open TemporalZoneTypes (Plain Encoded encoded)
variable {S : Type} {w t u z : World S} {r : Realm} {te : TypeErrorInfo}
  {b : Entry} {p : Program} {strict : Bool} {v : V} {x : Text} {opt : Option Text}
  {i j k : ObjectId} {m : Method} {a : TemporalZoneBag.Kind} {fn : ObjectId}

def duration (d : Duration) : Point := ⟨.duration d,0⟩
def mixed : Point := duration {years := 1,hours := 24}
def count (n : Int) : Point := duration {months := 1,days := n}
def epoch (a : TemporalZoneBag.Kind) : Int := if a = .compare then 1000000000987654321 else 0
def peer (a : TemporalZoneBag.Kind) : Point := ⟨.zonedUTC (epoch a),0⟩

def fixed (d : Int) : Input :=
  ⟨.duration,[.integer 0,.integer 1,.integer 0,.integer d]⟩

def annual : Input :=
  ⟨.duration,[.integer 1,.integer 0,.integer 0,.integer 0,.integer 24]⟩

def zoned (a : TemporalZoneBag.Kind) : Input :=
  ⟨.zonedDateTime,[.big (epoch a),.text (ascii "UTC")]⟩

def Built (strict : Bool) (r : Realm) (b : Entry) (w : World S)
    (input : Input) (pt : Point) (i : ObjectId) (t : World S) :=
  TemporalBuiltin.Resolved strict w.heap r.root r.ctor (.ctor b.site.family.name) ∧
  r.calls r.ctor = true ∧ input.family = b.site.family ∧ TemporalRound.Converted input pt ∧
  Created r w pt i t ∧ Held r t pt i

theorem build {arg : Input} {pt : Point} (strict : Bool) (h : Home r te fn b w)
    (f : arg.family = b.site.family) (eq : TemporalRound.prepare arg = some pt) :
    ∃ i t, Built strict r b w arg pt i t ∧ Held r t pt i ∧ w.extendsHeap t := by
  have conv := TemporalRound.converted eq
  obtain ⟨i,t,fresh,held,more⟩ := TemporalRound.create r w conv.valid
  exact ⟨_,_,⟨TemporalBuiltin.resolved strict (.ctor h.global.site.first),
    h.callable,f,conv,fresh,held⟩,held,more⟩

def Bound (r : Realm) (b : Entry) (i j : ObjectId) (w : World S) : Prop :=
  match b with
  | .relative .compare => Held r w (count 280) i ∧ Held r w (count 281) j
  | .relative _ => Held r w mixed i ∧ j = i
  | .zoned .create => True
  | .zoned a => Held r w (peer a) i

theorem Bound.more (h : Bound r b i j w) (ext : w.extendsHeap t) : Bound r b i j t := by
  cases b with
  | relative m => cases m with
    | compare => exact ⟨h.1.more ext,h.2.more ext⟩
    | round | total => exact ⟨h.1.more ext,h.2⟩
  | zoned a => cases a with
    | create => trivial
    | _ => exact Held.more h ext

def Initial (strict : Bool) (r : Realm) (b : Entry) (w : World S) (i j : ObjectId)
    (t : World S) : Prop :=
  match b with
  | .relative .compare => ∃ u,
      Built strict r b w (fixed 280) (count 280) i u ∧ Built strict r b u (fixed 281) (count 281) j t
  | .relative _ => Built strict r b w annual mixed i t
  | .zoned .create => w = t
  | .zoned a => Built strict r b w (zoned a) (peer a) i t

theorem initial (strict : Bool) (h : Home r te fn b w) :
    ∃ i j t, Initial strict r b w i j t ∧ Bound r b i j t ∧ w.extendsHeap t := by
  cases b with
  | relative m =>
    cases m with
    | compare =>
      obtain ⟨i,u,first,a,wu⟩ := build (arg := fixed 280) (pt := count 280) strict h rfl rfl
      obtain ⟨j,t,second,b,ut⟩ := build (arg := fixed 281) (pt := count 281) strict (h.keep wu) rfl rfl
      exact ⟨_,_,_,⟨u,first,second⟩,⟨a.more ut,b⟩,World.append wu ut⟩
    | round | total =>
      obtain ⟨i,t,made,held,more⟩ := build (arg := annual) (pt := mixed) strict h rfl rfl
      exact ⟨i,i,t,made,⟨held,rfl⟩,more⟩
  | zoned a =>
    have ok : TemporalRound.prepare (zoned a) = some (peer a) := by cases a <;> rfl
    cases a with
    | create => exact ⟨0,0,w,rfl,True.intro,World.unchanged _⟩
    | _ =>
      obtain ⟨i,t,made,held,more⟩ := build strict h rfl ok
      exact ⟨i,i,t,made,held,more⟩

end JsProof.Test262.TemporalOffsetTypes
