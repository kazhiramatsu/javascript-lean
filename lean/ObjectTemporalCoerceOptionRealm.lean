import ObjectStringConversion
import ObjectTag
import ObjectTemporalOptions

/-!
Projection of a realm for ToString with two object arguments. The
plain object inherits Object.prototype.toString. The observer supplies
two distinct accessors returning callable methods. Every event checks
both the receiver identity and the number of arguments.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.CoerceOption
open Options (Field ascii)
open Values (Number Text)

inductive Sample where
  | null | yes | no | symbol | number | big | plain | observer
  deriving Repr, Lean.ToExpr, DecidableEq

def Sample.value : Sample → Value
  | .null => .primitive .null
  | .yes => .primitive (.flag true)
  | .no => .primitive (.flag false)
  | .symbol => .symbol 2
  | .number => .primitive (.number (.ofNat 2))
  | .big => .primitive (.big 2)
  | .plain => .object 1
  | .observer => .object 2

inductive Event where
  | read (hint : Conversion.Hint)
  | invoke (hint : Conversion.Hint)

structure State where
  reply : Text
  events : List Event

def root : Object where
  properties := [(Conversion.toStringKey,.data (.object 3) true false true)]

def wrapper : Object where
  prototype := some 0
  properties := [(Conversion.valueOfKey,.accessor (some 5) none true true),
    (Conversion.toStringKey,.accessor (some 4) none true true)]

def realm (config : Object) (x : Text) (events : List Event := []) : Heap State :=
  {nodes := [root,{prototype := some 0},wrapper,{},{},{},{},{},config],extra := ⟨x,events⟩}

def record (h : Heap State) (e : Event) :=
  { h with extra := {h.extra with events := h.extra.events ++ [e]} }

def access : Calls State := fun f receiver args h =>
  match f,receiver,args with
  | 4,.object 2,[] => (.normal (.object 6),record h (.read .string))
  | 5,.object 2,[] => (.normal (.object 7),record h (.read .number))
  | _,_,_ => (.typeError,h)

def plain (h : Heap State) : Option (Outcome State Value) := do
  let (.normal tag,t) ← Objects.get access h 1 Tagging.tagKey (.object 1) 2 | none
  return (.normal (Tagging.render (Tagging.builtin false {}) tag),t)

def conversion : Conversion.Operations State where
  get h i k := Objects.get access h i k (.object i) h.nodes.length
  callable _ v := match v with
    | .object 3 | .object 6 | .object 7 => true
    | _ => false
  call h f self args := match f,self,args with
    | .object 3,.object 1,[] => plain h
    | .object 6,.object 2,[] =>
      some (.normal (.primitive (.text h.extra.reply)),record h (.invoke .string))
    | .object 7,.object 2,[] =>
      some (.normal (.primitive (.text h.extra.reply)),record h (.invoke .number))
    | _,_,_ => none

def ops : Strings.Ops State where
  codec := {
    number := fun n => if n = Number.ofNat 2 then some (ascii "2") else none
    big := fun n => if n = 2 then some (ascii "2") else none
    parse := fun _ => none
  }
  conversion := conversion
  toPrimitive := 1
  isRegExp := fun _ _ => none

end JsProof.Objects.Temporal.CoerceOption
