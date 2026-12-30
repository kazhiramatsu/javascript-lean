import ObjectIntlEndpointRules
import ObjectDateCallNow
import ObjectDateHint
import Test262IntlLocaleRangeNumbers
import Test262IntlConstructionFacts
import Test262SymbolIdentity

/-!
Reserve private locations for the two literals with throwing methods,
the Date wrapper and the two error prototypes. Only live variables are
accessible in the source grammar. The method lookup and its actual
argument list determine whether conversion reaches either poison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRangeErrors
open Values Objects


open Intl.Endpoints
open IntlConstruction (ctor calls proto)
open Conversion (toStringKey valueOfKey)

namespace Scene
abbrev Clock := Dates.CallNow.Reading
abbrev Store := Heap Unit
abbrev V := Objects.Value
def toPrimitive := Symbols.Constant.toPrimitive.id
def bare : Object := {prototype:=some 0}
def objectPrototype : Object :=
  {properties:=[(toStringKey,.data (.object 9) true false true),
    (valueOfKey,.data (.object 11) true false true)]}
def datePrototype := (bare.put valueOfKey (.data (.object 13) true false true)).put
  (.symbol toPrimitive) (.data (.object 14) false false true)
def dateInstance : Object := {prototype:=some 12}
def methodValue := bare.put valueOfKey (.fresh (.object 15))
def methodText := bare.put toStringKey (.fresh (.object 16))
def rangeId : ObjectId := 20
def harnessId : ObjectId := 21
def marker : Object := {prototype:=some harnessId}
def dateSlot : ObjectId := 19
def date : V := .object dateSlot
def identified (clock : Clock) := Dates.Epoch.finite clock.milliseconds
def now (clock : Clock) := (identified clock).value

def initial (s : Intl.Service) (suffix : List Object) : Store :=
  let front := objectPrototype :: (IntlConstruction.initial s).nodes.tail
  ⟨front ++ [bare,datePrototype,bare,bare,bare,bare,methodValue,methodText,
    dateInstance,bare,bare] ++ suffix,()⟩

def Stable (h : Store) := ∃ s tail, h = initial s tail
variable {h : Store}

theorem Stable.pushed (stable : Stable h) (o : Object) : Stable (h.allocate o).2 := by
  obtain ⟨s,tail,rfl⟩ := stable
  refine ⟨s,tail ++ [o],?_⟩
  simp only [initial,Heap.allocate,List.append_assoc]

def world (clock : Clock) (h : Store) : Dates.World Unit :=
  ⟨h,fun i => if i = dateSlot then some (identified clock) else none⟩

def dateValue (clock : Clock) (h : Store) (self : V) : Option (Outcome Unit V) := do
  let (result,next) ← Dates.enter (world clock h) self [] fun _ t _ w => some (.normal t.value,w)
  return (result,next.heap)

def thrown {A : Type} (h : Store) : Outcome Unit A :=
  (.throwValue (.object h.nodes.length),(h.allocate marker).2)

def invoke (clock : Clock) (h : Store) (fn self : V) (args : List V) :
    Option (Outcome Unit V) := do
  guard args.isEmpty
  match fn,self with
  | .object 11,.object _ => some (.normal self,h)
  | .object 13,_ => dateValue clock h self
  | .object 15,.object 17 | .object 16,.object 18 => some (thrown h)
  | _,_ => none

def base (clock : Clock) : Conversion.Operations Unit where
  get h i k := Objects.get calls h i k (.object i) 3
  callable _ fn := match fn with
    | .object id => [9,11,13,14,15,16].contains id
    | _ => false
  call := invoke clock

def invokeWithHint (clock : Clock) (h : Store) (fn self : V) (args : List V) :=
  match fn,args with
  | .object 14,[hint] => Dates.ToPrimitive.run (base clock) h self hint
  | _,_ => invoke clock h fn self args

def ops (clock : Clock) : Strings.Ops Unit where
  codec := IntlLocaleRange.codec
  conversion := {base clock with call:=invokeWithHint clock}
  toPrimitive := toPrimitive
  isRegExp := fun _ _ => none

theorem exact (clock : Clock) : Dates.TimeClip.run (.ofInt clock.milliseconds) = identified clock :=
  Dates.TimeClip.exact clock.valid

theorem entered (clock : Clock) (h : Store) :
    dateValue clock h date = some (.normal (now clock),h) := rfl

theorem preferred (clock : Clock) (stable : Stable h) :
    Dates.ToPrimitive.Steps (base clock) h (Conversion.Exotic.argument (some .number))
      date (.normal (now clock),h) := by
  obtain ⟨s,tail,rfl⟩ := stable
  exact Dates.ToPrimitive.run_iff.mp rfl

theorem unwrapped (clock : Clock) (stable : Stable h) :
    Conversion.Exotic.Converts (ops clock).conversion toPrimitive h (some .number)
      date (.normal (now clock),h) := by
  have seen := preferred clock stable
  obtain ⟨s,tail,rfl⟩ := stable
  apply Conversion.Exotic.FromObject.called (method:=.object 14) (t:=initial s tail)
    (out:=(.normal (now clock),initial s tail)) rfl rfl rfl
  exact Dates.ToPrimitive.run_iff.mpr seen

theorem value_throws (clock : Clock) (stable : Stable h) :
    Conversion.Exotic.Converts (ops clock).conversion toPrimitive h (some .number)
      (.object 17) (thrown h) := by
  obtain ⟨s,tail,rfl⟩ := stable
  exact Conversion.Exotic.run_iff.mp rfl

theorem text_throws (clock : Clock) (stable : Stable h) :
    Conversion.Exotic.Converts (ops clock).conversion toPrimitive h (some .number)
      (.object 18) (thrown h) := by
  obtain ⟨s,tail,rfl⟩ := stable
  exact Conversion.Exotic.run_iff.mp rfl

end Scene
end JsProof.Test262.IntlRangeErrors
