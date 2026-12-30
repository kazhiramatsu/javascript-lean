import Test262TemporalIntlCalendarBag

/-!
Dispatch and brand validation precede calendar conversion. The
static duration comparison makes two fresh copies before relativeTo.
The calendar argument fails independently of the Intl calendar slot.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIntlCalendar
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready)
open TemporalTypes (Part Atom Bag TypeErrorInfo)
open TemporalDurationString (Stored Make allocate)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
open TemporalLex (Reader take word string)
open IntrinsicOwn (Reads)
open Assign (bind_some_iff lengthKey indexKey)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available)
open IntrinsicOwn (HasSlot)

open TemporalDurationOperand (Copy copied)

def Member (r : Realm) (s : Site) (i arg : ObjectId) (u v : World S) :=
  (∀ call, Get call u.heap i (key s.method.name) (.object i) 2
    (.normal (.object r.fn),u.heap)) ∧
  ∀ (A : Type) (k : ObjectId → List V → Heap S → Option (Outcome S A)),
    enter v.slots (.require s.family) (.object i) [.object arg] v.heap k =
      k i [.object arg] v.heap

inductive Entered (r : Realm) (arg : ObjectId) (u v : World S) :
    Params → Refs → World S → Prop where
  | fromBag {f} : Entered r arg u v (.fromBag f) .none v
  | replace {p i} : Member r (Params.replace p).site i arg u v →
      Entered r arg u v (.replace p) (.one i) v
  | rounding {p tot i} : Member r (Params.rounding p tot).site i arg u v →
      Entered r arg u v (.rounding p tot) (.one i) v
  | compare {x y i j d e k l t z} :
      Copy r v d i k t → Copy r t e j l z →
      Entered r arg u v (.compare x y) (.pair i j d e) z

variable {S : Type} {w u v z t : World S} {r : Realm} {s : Site} {a : Intrinsics}
  {p : Program} {q : Params} {i : ObjectId} {ids : Refs} {f : Service}

theorem member (live : Live r a s u) (ready : Ready r u s.family i) (later : u.extendsHeap v)
    (ok : s.method.instanceCall = true) (arg : ObjectId) : Member r s i arg u v :=
  ⟨live.lookup ready ok,fun _ k => accepted (ready.preserved later).branded _ _ k⟩

theorem enterCall (arg : ObjectId) (pre : Live r a q.site u)
    (refs : Held r u q ids) (later : u.extendsHeap v) :
    ∃ z, Entered r arg u v q ids z ∧ v.extendsHeap z := by
  cases refs with
  | fromBag => exact ⟨_,.fromBag,World.unchanged _⟩
  | replace ready => exact ⟨_,.replace (member pre ready later rfl arg),World.unchanged _⟩
  | rounding ready =>
    refine ⟨_,.rounding (member pre ready later ?_ arg),World.unchanged _⟩
    simp only [Params.site]
    split <;> rfl
  | compare left right =>
    obtain ⟨j,t,first⟩ := copied (left.keep later)
    obtain ⟨l,z,second⟩ := copied (right.keep (World.append later first.growth))
    exact ⟨_,.compare first second,World.append first.growth second.growth⟩

def Refused (a : Intrinsics) (f : Service) (z : World S) (i : ObjectId) :=
  ServiceObject a f z i ∧ ∀ slots, extract z i slots = (.typeError,z.heap)

def Throws (strict : Bool) (r : Realm) (a : Intrinsics) (p : Program) (ids : Refs)
    (f : Service) (i : ObjectId) (w t : World S) :=
  p.site.supported = true ∧
  ∃ arg u v z, Argument strict r p i arg w u v ∧
    Resolved strict u.heap r.root r.fn p.site.target ∧
    Entered r arg u v p.params ids z ∧ Path p.site.method z i arg ∧
    Refused a f z i ∧ TemporalTypes.Caught r a.errors z t .type

theorem throws (strict : Bool) (supported : p.site.supported = true)
    (live : Live r a p.site w) (held : Held r w p.params ids) (intl : ServiceObject a f w i) :
    ∃ t, Throws strict r a p ids f i w t ∧ w.extendsHeap t := by
  obtain ⟨arg,u,v,placed⟩ := argument strict r p i w live.clean
  have base := live.later placed.binding
  obtain ⟨z,called,vz⟩ := enterCall arg base (held.later placed.binding) placed.actual
  have wz := World.append placed.binding (World.append placed.actual vz)
  have obj := intl.later wz
  obtain ⟨t,error,zt⟩ := caught (live.later wz).error
  exact ⟨_,⟨supported,_,_,_,_,placed,base.path strict,called,placed.lookup z vz,
    ⟨obj,unbranded obj.internal⟩,error⟩,World.append wz zt⟩

end JsProof.Test262.TemporalIntlCalendar
