import Test262DateFieldThrowTerms
import ObjectDenseApply

/-! Project the shared Date realm onto the observed object, two
distinct functions and the current dense argument list. The trace logs
the actual called function, this value, arguments and thrown payload. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000
namespace JsProof.Test262.DateFieldThrow
open Objects Dates
open Dates.Parameter (Site)
open GeneratorMeta (key V)

def bad : V := .object 11
def textFn : V := .object 12
def numericFn : V := .object 13
def listId := 14

def object : Object := {prototype := some 0, properties := [
  (Conversion.toStringKey,.fresh textFn),(Conversion.valueOfKey,.fresh numericFn)]}

structure Event where
  fn : V
  self : V
  args : List V
  thrown : V

abbrev Log := List Event
abbrev Memory := Heap Log
abbrev Store := World Log

def inputs (ts : List Term) := ts.map Term.value ++ [bad]

def row (ts : List Term) := ArrayCallback.Dense.buffer (some 15) (inputs ts)

def initial (ts : List Term) (log : Log) : Store where
  heap := ⟨DateStatics.state.nodes ++ [object,DateStatics.base,DateStatics.base,
    row ts,{prototype := some 0}],log⟩
  internal _ := none

def inert : Objects.Calls Log := fun _ _ _ h => (.typeError,h)

def raised (h : Memory) (fn self : V) (vs : List V) (n : Nat) : Outcome Log V :=
  (.throwValue (scalar n),{h with extra := ⟨fn,self,vs,scalar n⟩::h.extra})

def ops (p : Program) : Conversion.Operations Log where
  get h i k := Objects.get inert h i k (.object i) 2
  callable _ fn := decide (fn = textFn ∨ fn = numericFn)
  call h fn self vs :=
    if fn = textFn then some (raised h fn self vs p.textThrow)
    else if fn = numericFn then some (raised h fn self vs p.numericThrow)
    else none

def hit (p : Program) : Event := ⟨numericFn,bad,[],scalar p.numericThrow⟩
def post (p : Program) (ts : List Term) (log : Log) :=
  (initial ts (hit p :: log)).heap

structure Installed (h : Memory) : Prop where
  date : Get inert h 10 (key "Date") (.object 10) 1 (.normal (.object 5),h)
  utc : Get inert h 5 (key "UTC") (.object 5) 1 (.normal (.object 9),h)
  absent : Get inert h 11 (.symbol 0) bad 2 (.normal .undef,h)
  text : Get inert h 11 Conversion.toStringKey bad 2 (.normal textFn,h)
  first : Get inert h 11 Conversion.valueOfKey bad 2 (.normal numericFn,h)

theorem installed (ts : List Term) (log : Log) : Installed (initial ts log).heap := by
  constructor
  · exact get_iff.mpr rfl
  · exact get_iff.mpr rfl
  · exact get_iff.mpr rfl
  · exact get_iff.mpr rfl
  · exact get_iff.mpr rfl

theorem throws_first (p : Program) (ts : List Term) (log : Log) (hint : Option Conversion.Hint)
    (priority : (hint.getD .number).first = Conversion.valueOfKey) :
    Conversion.Exotic.Converts (ops p) 0 (initial ts log).heap hint bad
      (.throwValue (scalar p.numericThrow),post p ts log) := by
  have state := installed ts log
  refine Conversion.Exotic.FromObject.fallback (method := .undef)
    (t := (initial ts log).heap) (get_iff.mp state.absent) rfl ?_
  apply Conversion.Ordinary.thrown
  rw [priority]
  exact Conversion.Attempts.called (v:=numericFn) (t:=(initial ts log).heap)
    (out:=(.throwValue (scalar p.numericThrow),post p ts log))
    (get_iff.mp state.first) rfl rfl

end JsProof.Test262.DateFieldThrow
