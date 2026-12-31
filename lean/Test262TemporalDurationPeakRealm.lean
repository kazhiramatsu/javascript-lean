import Test262TemporalDurationPeakPlan

/-!
The constructor, selected operation, with and total are resolved on the same objects. Keep the clean prototypes needed to build the nested table and to read its literal property bags.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationPeak
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Resolution (save Saved)
open DurationTime (fixed sum Sum)
open Rounding (orient)
open TemporalDurationReject (Fields Pristine Prepared)
open TemporalDurationLimit (Source Row Pair Pairs Loaded Unpack Destructure label)
open TemporalDurationString (Stored Make make_duration)
open TemporalDurationTables (operand Converted converted)
open TemporalInvalid (Realm Live MemberLookup Enters Site)
open TemporalBuiltin (ValueSlot Resolved)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t u v z : World S} {i j k l fn : ObjectId} {r : Realm}
  {neg sub strict : Bool} {d a b c : Duration} {row : Row} {ys : List Row} {x y : V} {m : Mode}

structure Env where
  base : Realm
  objectFn : ObjectId
  withFn : ObjectId
  totalFn : ObjectId

def withSite : Site := ⟨.duration,.withFields⟩
def totalSite : Site := ⟨.duration,.total⟩

def Env.patched (e : Env) : Realm := {e.base with fn := e.withFn}
def Env.totals (e : Env) : Realm := {e.base with fn := e.totalFn}

structure Context (e : Env) (m : Mode) (w : World S) : Prop where
  live : Live e.base m.site w
  clean : Pristine e.base e.objectFn w
  construct : e.base.calls e.base.ctor = true
  patch : Live e.patched withSite w
  total : Live e.totals totalSite w

variable {e : Env}

theorem Context.keep (h : Context e m w) (ext : w.extendsHeap t) : Context e m t :=
  ⟨h.live.preserved ext,h.clean.preserved ext,h.construct,h.patch.preserved ext,h.total.preserved ext⟩

namespace Example
open TemporalInvalid.Example (box ctor)

def env : Env :=
  ⟨{TemporalDurationReject.Example.realm with calls := fun i => [3,5,7,12,13].contains i},11,12,13⟩

def proto (m : Mode) :=
  ((box m.site.op.name 5).put (key "with") (.data (.object 12) true false true)).put
    (key "total") (.data (.object 13) true false true)

def world (m : Mode) : World Unit :=
  ⟨⟨[box "Duration" 3,{},{},ctor m.site,proto m,{},box "constructor" 7,{},
    {},{},{prototype := some 1},{prototype := some 1},{},{}],()⟩,fun _ => none,0⟩

theorem context (m : Mode) : Context env m (world m) := by
  have live : Live env.base m.site (world m) := by
    refine ⟨⟨box "Duration" 3,rfl,rfl⟩,⟨ctor m.site,rfl,?_⟩,?_,rfl,⟨box "constructor" 7,rfl,rfl⟩⟩
    · cases m <;> rfl
    · cases m with
      | factory => exact ⟨ctor Mode.factory.site,rfl,rfl⟩
      | compare => exact ⟨ctor Mode.compare.site,rfl,rfl⟩
      | plus => exact ⟨proto .plus,rfl,rfl⟩
      | minus => exact ⟨proto .minus,rfl,rfl⟩
  refine ⟨live,⟨⟨{},rfl,rfl,fun _ => rfl⟩,
    ⟨{prototype := some 1},rfl,rfl,fun _ => rfl⟩,
    ⟨{prototype := some 1},rfl,rfl,fun _ => rfl⟩⟩,rfl,
    ⟨live.first,live.second,⟨proto m,rfl,?_⟩,rfl,live.error⟩,
    ⟨live.first,live.second,⟨proto m,rfl,?_⟩,rfl,live.error⟩⟩
  all_goals cases m <;> rfl

end Example

end JsProof.Test262.TemporalDurationPeak
