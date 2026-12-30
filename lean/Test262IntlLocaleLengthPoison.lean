import Test262IntlLocaleLengthRealm

/-!
The direct accessor and all five successive data-property values.
ValueOf, exotic and ToString paths allocate distinct exceptions.
The last two inputs throw during ToNumber, before the otherwise
indistinguishable missing-options TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleLength
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl.Canonical
open Intl.Canonical.Effect (Memory Log ordinary Event)
open Conversion (valueOfKey toStringKey)
open Assign (lengthKey)

def record (h : Memory) (events : List Event) : Memory := {h with extra:=h.extra ++ events}
def failed (h : Memory) (events : List Event) := ((record (openInstance h) events).allocate marker).2

namespace Direct

def first := initial ordinary
def installed := first.setNode receiver (ordinary.put lengthKey Effect.getter)
def events : Log := [.length,.call 6 (.object receiver) []]
def last := failed installed events

structure Checked : Prop where
  descriptor : Effect.accessor first lengthKey = some (.normal (.object receiver),installed)
  getterCall : Get getter (Effect.log (openInstance installed) .length) receiver lengthKey
    (.object receiver) 2 (.throwValue (.object 16),last)
  abrupt : Raised installed last 16
  trace : last.extra = events

theorem checked : Checked := by
  refine ⟨?_,get_iff.mpr ?_,raised ?_ ?_ ?_ ?_,?_⟩
  all_goals first | unfold allocate;kernel_rfl | kernel_rfl

end Direct

namespace Updates

def data (value : V) := ordinary.put lengthKey (.fresh value)
def put (h : Memory) (value : V) := h.setNode receiver (data value)
def update (h : Memory) (value : V) : Prop :=
  Set Effect.reject h receiver lengthKey value (.object receiver) 1 (.normal true,put h value)

def first := initial (data (.object 4))
def called : Log := [.length,.convert exoticKey,.convert valueOfKey,.call 10 (.object 4) []]
def afterFirst := failed first called

def exoticObject := ordinary.put exoticKey (desc 14)
def next := (afterFirst.allocate exoticObject).2
def second := put next (.object 17)
def converted : Log := [.length,.convert exoticKey,.call 14 (.object 17) [str "number"]]
def afterSecond := failed second converted

def stringObject := ordinary.put toStringKey (desc 13)
def allocated := (afterSecond.allocate stringObject).2
def third := put allocated (.object 20)
def rendered : Log := [.length,.convert exoticKey,.convert valueOfKey,.call 9 (.object 20) [],
  .convert toStringKey,.call 13 (.object 20) []]
def afterThird := failed third rendered

def fourth := put afterThird (.symbol 13)
def afterFourth := Effect.log (openInstance fourth) .length
def bigOne : V := .primitive (.big 1)
def fifth := put afterFourth bigOne
def last := Effect.log (openInstance fifth) .length

structure First : Prop where
  firstThrow : Raised first afterFirst 16
  newExotic : afterFirst.allocate exoticObject = (17,next)
  write : update next (.object 17)
  secondThrow : Raised second afterSecond 19
  order : afterSecond.extra = called ++ converted

theorem verifiedFirst : First := by
  refine ⟨raised ?_ ?_ ?_ ?_,?_,set_iff.mpr ?_,raised ?_ ?_ ?_ ?_,?_⟩
  all_goals first | unfold allocate;kernel_rfl | kernel_rfl

structure Next : Prop where
  newString : afterSecond.allocate stringObject = (20,allocated)
  changed : update allocated (.object 20)
  base : Get Effect.reject (openInstance third) 20 valueOfKey (.object 20) 2
    (.normal (.object 9),openInstance third)
  thirdThrow : Raised third afterThird 22
  order : afterThird.extra = called ++ converted ++ rendered

theorem verifiedNext : Next := by
  refine ⟨?_,set_iff.mpr ?_,get_iff.mpr ?_,raised ?_ ?_ ?_ ?_,?_⟩
  all_goals first | unfold allocate;kernel_rfl | kernel_rfl

structure Last : Prop where
  symbol : update afterThird (.symbol 13)
  symbolError : Rejected fourth afterFourth
  bigint : BigIntConversion.invoke (num 1) = some (.value 1)
  written : update afterFourth bigOne
  bigError : Rejected fifth last
  order : last.extra = called ++ converted ++ rendered ++ [.length,.length]

theorem verifiedLast : Last := by
  refine ⟨set_iff.mpr ?_,rejected ?_ ?_,?_,set_iff.mpr ?_,rejected ?_ ?_,?_⟩
  all_goals first | unfold allocate;kernel_rfl | kernel_rfl

def Checked := First ∧ Next ∧ Last

theorem checked : Checked := ⟨verifiedFirst,verifiedNext,verifiedLast⟩

end Updates
end JsProof.Test262.IntlLocaleLength
