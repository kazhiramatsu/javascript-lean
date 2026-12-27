import ObjectAccess
import Test262ObjectValues
import Test262AsyncEdgeComplete

/-!
The actual array is part of the ordinary object heap. Reading a getter requires its original receiver and an empty argument list. The three reserved object slots represent the return argument, delegate and delegate result record.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldTicks
open Objects
open GeneratorMeta (ascii key)

inductive Tag where
  | start | stop | getThen | getReturn
  | tick1 | tick2 | tick3
  | g1 | g2 | g3 | g4
  deriving Lean.ToExpr, DecidableEq

def Tag.text : Tag → Values.Text
  | .start => ascii "start"
  | .stop => ascii "stop - never reached"
  | .getThen => ascii "get then"
  | .getReturn => ascii "get return"
  | .tick1 => ascii "tick 1"
  | .tick2 => ascii "tick 2"
  | .tick3 => ascii "tick 3"
  | .g1 => ascii "g1 ret"
  | .g2 => ascii "g2 ret"
  | .g3 => ascii "g3 ret"
  | .g4 => ascii "g4 ret"

inductive Form where
  | endings | plain | delegated
  deriving Lean.ToExpr, DecidableEq

structure Program where
  form : Form
  expected : List Values.Text
  deriving Lean.ToExpr

abbrev Store := Heap (List Tag)

def specimen (prior : List Tag) : Store :=
  ⟨[{properties := [(key "then",.accessor (some 3) none true true)]},
    {properties := [(key "return",.accessor (some 4) none true true)]},
    {properties := [(key "done",.fresh (.primitive (.flag false)))]}],prior⟩

def emit (h : Store) (tag : Tag) : Store := {h with extra := h.extra ++ [tag]}

def call : Calls (List Tag)
  | 3, .object 0, [], h => (.normal .undef,emit h .getThen)
  | 4, .object 1, [], h => (.normal .undef,emit h .getReturn)
  | _, _, _, h => (.throwValue .undef,h)

def read (h : Store) (receiver : Nat) (property : String) (expected : Objects.Value) :
    Option Store := do
  let (.normal v,t) ← get call h receiver (key property) (.object receiver) h.nodes.length | none
  guard (decide (v = expected))
  return t

/-- Promise resolution synchronously reads then on each object, even
when its value is not callable. Abrupt or callable results are not in
this fragment. Absence is permitted on ordinary data records. -/
def prepare (h : Store) : Async.Value → Option Store
  | .scalar _ => some h
  | .object id => read h id "then" .undef
  | _ => none

def innerValue (h : Store) : Option Store := do
  let h ← read h 2 "done" (.primitive (.flag false))
  read h 2 "value" .undef

def missingReturn (h : Store) : Option Store := read h 1 "return" .undef

theorem noCall (prior : List Tag) :
    prepare (specimen prior) (.object 2) = some (specimen prior) ∧
    innerValue (specimen prior) = some (specimen prior) :=
  ⟨rfl,rfl⟩

theorem firstLookup (prior : List Tag) :
    prepare (specimen prior) (.object 0) = some (specimen (prior ++ [.getThen])) := rfl

theorem returnLookup (prior : List Tag) :
    missingReturn (specimen prior) = some (specimen (prior ++ [.getReturn])) := rfl

theorem delegatedEffects (prior : List Tag) :
    ((missingReturn (specimen prior)).bind fun h => prepare h (.object 0)) =
      some (specimen (prior ++ [.getReturn,.getThen])) := by
  rw [returnLookup,Option.bind_some,firstLookup,List.append_assoc]
  rfl

theorem wrongReceiver (h : Store) :
    call 3 (.object 1) [] h = (.throwValue .undef,h) ∧
    call 4 (.object 0) [] h = (.throwValue .undef,h) := ⟨rfl,rfl⟩

end JsProof.Test262.AsyncYieldTicks
