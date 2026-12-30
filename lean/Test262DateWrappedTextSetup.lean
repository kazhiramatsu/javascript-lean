import Test262StringExoticObject
import ObjectDateArgument
import Test262DateValueSlot

/-! The String object carries [[StringData]] and lacks [[DateValue]].
An ordinary lookup of valueOf reaches String.prototype, where the
String brand is checked before the original text is returned. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.DateWrappedText
open Objects Dates
open Values (Text)
open BoxedBrand (State Receiver freshId)
open GeneratorMeta (key V)

def initial (s : Text) : Dates.World State := ⟨StringExotic.heap s,fun _ => none⟩
def wrapper : V := .object freshId
def stringFn : V := .object BoxedBrand.Method.stringValue.id
def text (s : Text) : V := .primitive (.text s)
def inert : Objects.Calls State := fun _ _ _ h => (.typeError,h)

def ops : Conversion.Operations State where
  get h i k := Objects.get inert h i k (.object i) 3
  callable _ fn := decide (fn = stringFn)
  call h fn self args :=
    if fn = stringFn then some (BoxedBrand.invoke .stringValue h.extra.slots self args,h)
    else none

structure Selected (s : Text) : Prop where
  created : StringExotic.Created s
  absent : (initial s).slot wrapper = none
  hint : Get inert (initial s).heap freshId (.symbol 0) wrapper 3
    (.normal .undef,(initial s).heap)
  first : Get inert (initial s).heap freshId Conversion.valueOfKey wrapper 3
    (.normal stringFn,(initial s).heap)
  value : BoxedBrand.ThisValue .string (initial s).heap.extra.slots wrapper (.text s)
  select : Conversion.Exotic.Converts ops 0 (initial s).heap none wrapper
    (.normal (text s),(initial s).heap)

theorem selected {s : Text} (good : (Receiver.string s).valid = true) : Selected s := by
  have made := StringExotic.created good
  have missing := made.exotic (.symbol 0)
  have noValue := made.exotic Conversion.valueOfKey
  have root := BoxedBrand.keeps (.string s) .posZero
    (show BoxedBrand.initial.node 0 = some (BoxedBrand.parent none 6) from rfl)
  have parent := BoxedBrand.keeps (.string s) .posZero (BoxedBrand.home .string)
  have hint : Get inert (initial s).heap freshId (.symbol 0) wrapper 3
      (.normal .undef,(initial s).heap) :=
    ⟨_,Search.parent made.lookup missing rfl
      (Search.parent parent rfl rfl (Search.missing root rfl rfl)),.absent⟩
  have first : Get inert (initial s).heap freshId Conversion.valueOfKey wrapper 3
      (.normal stringFn,(initial s).heap) :=
    ⟨_,Search.parent made.lookup noValue rfl
      (Search.own (d:=BoxedBrand.link 13) parent rfl),.data⟩
  have value : BoxedBrand.ThisValue .string (initial s).heap.extra.slots wrapper (.text s) :=
    .boxed made.stored rfl
  refine ⟨made,rfl,hint,first,value,?_⟩
  refine Conversion.Exotic.FromObject.fallback (method:=.undef)
    (t:=(initial s).heap) (get_iff.mp hint) rfl ?_
  apply Conversion.Ordinary.immediate
  refine Conversion.Attempts.called (v:=stringFn) (t:=(initial s).heap)
    (out:=(.normal (text s),(initial s).heap)) (get_iff.mp first) rfl ?_
  have exactText := BoxedBrand.branded (m:=.stringValue) value []
  exact congrArg (fun c => some (c,(initial s).heap)) exactText

end JsProof.Test262.DateWrappedText
