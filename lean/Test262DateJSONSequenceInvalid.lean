import Test262DateJSONSequenceRealm
import ObjectJSONWriteMachine
import ObjectDateClipWrite
import ObjectDateCallNow
import Test262DateValueSlot
import ObjectDateHint

/-! setTime writes an invalid Date independent of the current clock.
The built-in conversion hook uses Date.valueOf with Number preference
and therefore skips any lookup of toISOString. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateJSONSequence
open Objects Objects.Dates
open Values (Number Text Datum)
open GeneratorMeta (key V str flag num ascii)
open Dates.CallNow (Reading)

def fresh (now : Reading) := initial.push (DateRealm.plain realm) (some (.finite now.milliseconds))
def reset (now : Reading) := (fresh now).put 27 .invalid

structure Reset (now : Reading) : Prop where
  allocation : DateRealm.Created realm initial (.finite now.milliseconds) 27 (fresh now)
  method : ∀ call, Get call (fresh now).heap 27 (key "setTime") (.object 27) 2
    (.normal (.object 22),(fresh now).heap)
  callable : realm.calls 22 = true
  arguments : ∀ ops, Strings.toNumber ops (fresh now).heap (ClipWrite.arg .nan) =
    some (.normal .nan,(fresh now).heap)
  written : ClipWrite.Steps (fresh now) (.object 27) .nan (.normal .invalid) (reset now)
  invalid : (reset now).internal 27 = some .invalid
  heap : (reset now).heap = (initial.heap.allocate (DateRealm.plain realm)).2

theorem reset_all (now : Reading) : Reset now := by
  obtain ⟨old,obj,slot,ext⟩ := initial.pushed (DateRealm.plain realm)
    (some (.finite now.milliseconds))
  exact ⟨⟨rfl,captured.prototype,old,rfl,⟨obj,slot,now.valid⟩,ext⟩,
    fun _ => get_iff.mpr rfl,rfl,fun _ => rfl,
    ClipWrite.run_iff.mp rfl,(fresh now).put_here _ _,rfl⟩

def holder := ({prototype:=some 7} : Object).put (key "p") (.fresh (.object 27))

def ready : H := (initial.heap.allocate (DateRealm.plain realm)).2
def input : H := (ready.allocate holder).2
def output : H := (input.allocate (Reviver.root 7 (.object 28))).2

def world (h : H) : W := ⟨h,fun i => if i = 27 then some .invalid else none⟩

theorem slot (now : Reading) (i : ObjectId) :
    (world output).internal i = (reset now).internal i := by
  cases (inferInstance : Decidable (i = 27)) with
  | isTrue eq =>
    subst i
    exact (reset_all now).invalid.symm
  | isFalse eq =>
    change (if i = 27 then _ else _) =
      if i = 27 then _ else if i = 27 then _ else _
    rw [ite_eq_right eq,ite_eq_right eq,ite_eq_right eq];rfl

def inert : Calls Locals := fun _ _ _ h => (.typeError,h)
def box : Boxing.Realm Locals := ⟨7,fun _ => none,fun l _ _ => l⟩

def native : Conversion.Operations Locals where
  get h i k := Objects.get inert h i k (.object i) 3
  callable _ v := match v with | .object f => realm.calls f | _ => false
  call h f self args := match f,self,args with
    | .object 18,.object i,[] => do
      let (v,t) ← DateValueSlot.invoke (world h) i
      return (.normal v,t.heap)
    | _,_,_ => none

def dateOps : ToJSON.Ops Locals :=
  ⟨box,{native with call := fun h f self args =>
    match f,args with
    | .object 9,[hint] => ToPrimitive.run native h self hint
    | _,_ => none},DateHintRealm.symbol⟩

structure InvalidJSON : Prop where
  inherited : ∀ call, Get call output 27 (key "toJSON") (.object 27) 3
    (.normal (.object 11),output)
  slot : DateValueSlot.invoke (world output) 27 = some (.primitive (.number .nan),world output)
  hint : ToPrimitive.Steps native output (Conversion.Exotic.argument (some .number))
    (.object 27) (.normal (.primitive (.number .nan)),output)
  json : ToJSON.Steps dateOps output (.object 27) (.normal (.primitive .null),output)

theorem invalidJSON : InvalidJSON :=
  ⟨fun _ => get_iff.mpr rfl,rfl,ToPrimitive.run_iff.mp rfl,ToJSON.run_iff.mp rfl⟩

end JsProof.Test262.DateJSONSequence
