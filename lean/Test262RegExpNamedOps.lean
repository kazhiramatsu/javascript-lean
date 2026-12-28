import Test262RegExpCustom
import Test262RegExpMatches

/-! Match on named receivers. The individual flag accessors and the
intrinsic matcher both consult the entry for the actual receiver. An
ordinary script getter is invoked with its captured environment. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNamed
open Objects
open StringScripts (State World)
open RegExpClosures (Frame)
open Values (Text)

variable {x : Frame} {i : ObjectId}

def scope (x : Frame) : StringFlags.Scope :=
  {slots := x.literals.map fun p => (p.1,p.2.flags)}

theorem lookup (x : Frame) (i : ObjectId) :
    StringFlags.original (scope x) i = (x.pattern i).map RegExpSyntax.Literal.flags := by
  unfold StringFlags.original scope RegExpClosures.Frame.pattern
  generalize x.literals = xs
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    dsimp only [List.map]
    rw [List.find?_cons,List.find?_cons]
    dsimp only
    cases same : p.1 == i <;> first | rfl | exact ih

theorem brand (found : x.pattern i = some pat) :
    StringFlags.original (scope x) i = some pat.flags ∧
    RegExpClosures.slots x i = some pat.code := by
  rw [lookup,RegExpClosures.slots,found]
  exact ⟨rfl,rfl⟩

def getter (x : Frame) : Calls State := fun i self args h =>
  if (x.method i).isSome then RegExpClosures.access x i self args h
  else StringFlags.getter (scope x) i self args h

theorem callback (found : x.method i = some b)
    (hit : getter x i self args h = out) (valid : out ≠ RegExpClosures.unsupported h) :
    RegExpClosures.Executed ⟨self,args⟩ b.result h b.actions out := by
  rw [getter,found] at hit
  obtain ⟨body,method,done⟩ := RegExpClosures.accessed
    (x := x) (i := i) (receiver := self) (args := args) hit valid
  cases Option.some.inj (method.symm.trans found)
  exact done

theorem internal (f : RegExpFlags.Flag) (builtin : x.method (StringFlags.reading f) = none)
    (i : ObjectId) (h : World) :
    getter x (StringFlags.reading f) (.object i) [] h =
      (RegExpFlags.has StringFlags.prototype (StringFlags.original (scope x)) f (.object i),h) := by
  rw [getter,builtin]
  change StringFlags.getter (scope x) (StringFlags.reading f) (.object i) [] h = _
  rw [StringFlags.getter,StringFlags.found]

def ops (x : Frame) : Objects.RegExpMatches.Ops State where
  exec := {RegExpClosures.ops x with getter := getter x}
  flagsGetter := StringFlags.accessor
  arrayPrototype := RegExpSteps.ops.arrayPrototype
  budget := fun s => s.length + 3

end JsProof.Test262.RegExpNamed
