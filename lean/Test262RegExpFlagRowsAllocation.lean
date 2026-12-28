import ObjectRegExpFlagSpelling
import ObjectRegExpAllocation
import Test262RegExpUnicodeErrorRun

/-! Successful construction produces a fresh receiver with the
empty pattern, the supplied flags and a writable lastIndex set to
positive zero. Initializing this receiver preserves all older nodes. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpFlagRows
open Objects
open Values (Text)
open RegExpConstructor (raw ready Initialized initPattern)
open RegExpSpelling (legal Compiles compiled)
open RegExpInvalid (regexpName)
open RegExpUnicodeError (Extends prior names proto)
open StringFlags (Realm create original fresh)

def ops := {RegExpInvalid.ops with accepts := fun p f => p.isEmpty && legal f}

def request (f : Text) : RegExpFault.Input := ⟨[],some f⟩

structure Success (r : Realm) (f : Text) : Prop where
  name : regexpName.Read r.heap
  primitive : ops.strings.isRegExp r.heap (request f).value = some (.normal false,r.heap)
  prototype : Get ops.getter r.heap ops.ctor RegExpConstructor.protoKey (.object ops.ctor) ops.fuel
    (.normal (.object ops.proto),r.heap)
  fresh : r.heap.node (create r f).1 = none
  pending : (prior r.heap).node (create r f).1 = some (raw ops.proto)
  compiled : Compiles f
  init : Initialized ops (prior r.heap) (create r f).1 (request f).value f
    (.normal (ready (create r f).1 [] f),(create r f).2.heap)
  receiver : (create r f).2.heap.node (create r f).1 = some StringFlags.literal
  flags : original (create r f).2.scope (create r f).1 = some f

theorem initialized {r : Realm} (known : Extends r.heap)
    (size : Strings.allowed f = true) (ok : legal f = true) : Success r f := by
  have made := fresh r f
  refine ⟨(names known).2,rfl,proto known,made.1,r.heap.node_allocate _,
    compiled ok,?_,made.2.1,made.2.2.1⟩
  have source : RegExpConstructor.Converted ops (prior r.heap) (request f).value
      (.normal [],prior r.heap) := RegExpConstructor.convert_iff.mp rfl
  have codes := Strings.coerce_iff.mp
    (Strings.MatchCreation.primitive size ops.strings (prior r.heap))
  exact .normal source (.normal codes ⟨ok,.normal
    (RegExpConstructor.set_zero r.heap ops.proto ops.setter 2) rfl⟩)

theorem Success.run {r : Realm} (yes : Success r f) :
    initPattern ops (prior r.heap) (create r f).1 (request f).value f =
      some (.normal (ready (create r f).1 [] f),(create r f).2.heap) :=
  RegExpConstructor.initialize_iff.mpr yes.init

theorem Success.access {r : Realm} (yes : Success r f) (which : RegExpFlags.Flag) :
    RegExpFlags.has ops.proto (original (create r f).2.scope) which (.object (create r f).1) =
      .normal (.primitive (.flag (f.contains which.unit))) :=
  RegExpFlags.has_slot yes.flags

end JsProof.Test262.RegExpFlagRows
