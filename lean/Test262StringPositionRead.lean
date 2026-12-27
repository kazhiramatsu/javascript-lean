import Test262StringReader

/-! Six String.prototype algorithms with their actual names and
function lengths. Table offsets witness membership and are independent
of the Script and its expected answers. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000

namespace JsProof.Test262.StringPosition
open Objects.Strings

def resolve : String → Option Position
  | "at" => some (.one .atIndex)
  | "charAt" => some (.one .charAt)
  | "charCodeAt" => some (.one .charCodeAt)
  | "codePointAt" => some (.one .codePointAt)
  | "slice" => some (.span .slice)
  | "substring" => some (.span .substring)
  | _ => none

def library : StringScripts.Library Position where
  resolve := resolve
  name := Position.name
  arity := fun m => match m with | .one _ => 1 | .span _ => 2
  plan := Position.plan

def row : Properties.Table → Nat → Option Properties.Method
  | [],_ => none
  | x :: _,0 => some x
  | _ :: xs,n+1 => row xs n

theorem listed {table : Properties.Table} {entry : Properties.Method} (n : Nat)
    (ok : row table n = some entry) : entry ∈ table := by
  induction table generalizing n with
  | nil => cases ok
  | cons head tail ih =>
    cases n with
    | zero => cases ok;exact .head _
    | succ n => exact .tail _ (ih n ok)

theorem specified : library.Specified := by
  intro m
  cases m with
  | one k =>
    cases k with
    | atIndex => exact listed 15 rfl
    | charAt => exact listed 16 rfl
    | charCodeAt => exact listed 17 rfl
    | codePointAt => exact listed 18 rfl
  | span k =>
    cases k with
    | slice => exact listed 34 rfl
    | substring => exact listed 36 rfl

abbrev lexAll := DataViewNumericScan.lexAll
abbrev Program := StringScripts.Program
def parse := StringScripts.Parser.parse library
def check := StringScripts.check library
def Verified := StringScripts.Verified library

theorem verified (ok : check p = true) : Verified p := StringScripts.verified specified ok

end JsProof.Test262.StringPosition
