import Test262IntlUnboxMessages
import Test262IntlCompareSetup
import Test262NumberText
import Test262SymbolIdentity

/-!
Both tables enumerate the same four conversion results. An object with its own toString is called during the comparison. The message concatenation instead tries Object.prototype.valueOf, receives the original object, then calls toString again. Histories keep those effects in evaluation order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCompare
open Values Objects


open Intl.Options (ascii)
open Intl.Compare (text Comparator run converted resolved)
open Conversion (valueOfKey toStringKey)
abbrev V := Objects.Value

inductive Cell where
  | flag | num | hello | object
  deriving Repr, Lean.ToExpr, DecidableEq

def cells := [Cell.flag,.num,.hello,.object]
def Cell.index : Cell → Nat
  | .flag => 0 | .num => 1 | .hello => 2 | .object => 3
def Cell.key : Cell → Text
  | .flag => ascii "true"
  | .num => [53]
  | .hello => ascii "hello"
  | .object => ascii "good bye"

def Cell.value (c : Cell) (lit : Bool) : V :=
  if lit then text c.key else match c with
    | .flag => .primitive (.flag true)
    | .num => .primitive (.number (.ofNat 5))
    | .hello => text c.key
    | .object => .object 1

def rows (lit : Bool) := cells.map (fun x => x.value lit)
inductive Effect where
  | user | fallback
  deriving Repr, DecidableEq
abbrev Trace := List Effect
abbrev World := Heap Trace

def root := ({}:Object).put valueOfKey (.data (.object 2) true false true)
def literal := ({prototype:=some 0}:Object).put toStringKey (.fresh (.object 3))
def table (lit : Bool) := ArrayCallback.Dense.buffer (some 0) (rows lit)
def scene (left : Bool) (h : Trace) : World := ⟨[root,literal,{},{},table left,table (!left)],h⟩
def append (h : World) (e : Effect) := {h with extra:=h.extra ++ [e]}
def noCall : Calls Trace := fun _ _ _ h => (.typeError,h)

def invoke (h : World) (fn self : V) (args : List V) : Option (Outcome Trace V) :=
  match fn,self,args with
  | .object 2,.object 1,[] => some (.normal self,append h .fallback)
  | .object 3,.object 1,[] => some (.normal (text Cell.object.key),append h .user)
  | _,_,_ => none

abbrev codec := IntlUnbox.codec
def ops : Strings.Ops Trace where
  codec := codec
  conversion := {
    get := fun h i k => get noCall h i k (.object i) 2
    callable := fun _ fn => decide (fn = .object 2 ∨ fn = .object 3)
    call := invoke }
  toPrimitive := Symbols.Constant.toPrimitive.id
  isRegExp := fun _ _ => none

def touched (lit : Bool) (x : Cell) := !lit && decide (x = .object)
def custom (lit : Bool) (x : Cell) (events : Trace) :=
  if touched lit x then events ++ [.user] else events
def concat (lit : Bool) (x : Cell) (events : Trace) :=
  if touched lit x then (events ++ [.fallback]) ++ [.user] else events

def primitive (c : Cell) (lit : Bool) :=
  if touched lit c then text c.key else c.value lit

theorem five : codec.asText (.primitive (.number (.ofNat 5))) = some (.normal [53]) :=
  IntlUnbox.fiveText

theorem rendered (c lit) :
    codec.asText (primitive c lit) = some (.normal (Cell.key c)) := by
  cases c with
  | num => cases lit;exact five;rfl
  | _ => cases lit <;> rfl

theorem conversion (c : Cell) (left lit events) :
    Strings.toText ops (scene left events) (c.value lit) =
      some (.normal c.key,scene left (custom lit c events)) := by
  apply Strings.coerce_iff.mpr
  apply Strings.Coerced.value _ (rendered c lit)
  apply Conversion.Exotic.run_iff.mp
  cases c <;> cases lit <;> rfl

theorem plus (c : Cell) (left lit events) :
    Conversion.Exotic.Converts ops.conversion ops.toPrimitive (scene left events) none
      (c.value lit) (.normal (primitive c lit),scene left (concat lit c events)) ∧
    codec.asText (primitive c lit) = some (.normal c.key) := by
  refine ⟨Conversion.Exotic.run_iff.mp ?_,rendered c lit⟩
  cases c <;> cases lit <;> rfl

def after (left : Bool) (x y : Cell) (h : Trace) := custom (!left) y (custom left x h)
theorem pair (left : Bool) (x y : Cell) h (cmp : Comparator) :
    run ops (scene left h) (x.value left) [y.value (!left)] (resolved cmp) =
      some (.normal (cmp x.key y.key),scene left (after left x y h)) := by
  have first : Strings.nullish (x.value left) = false := by cases x <;> cases left <;> rfl
  exact converted (args:=[y.value (!left)]) first (conversion x left left h)
    (conversion y left (!left) _) (resolved cmp)

end JsProof.Test262.IntlCompare
