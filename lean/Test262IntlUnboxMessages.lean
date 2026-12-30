import Test262IntlUnboxValues
import ObjectIntlOptionRange
import ObjectExoticPrimitive

/-!
The diagnostic argument is evaluated before assert.throws runs its callback. BigInt uses explicit String with a string hint, including a Symbol special case. Concatenation in the Number script uses a default hint. Record the successful first candidate and preserve its effects for the failing method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlUnbox
open Values Objects


open Intl.Options (ascii)
open Conversion (valueOfKey toStringKey)

inductive Event where
  | tag (id : ObjectId)
  | value (big : Bool)
  deriving Repr, DecidableEq
abbrev Trace := List Event
abbrev World := Heap Trace
def tagId : ObjectId := 5
def object (fn : ObjectId) := ({prototype:=some 0} : Object).put valueOfKey (.fresh (.object fn))
def root := ({}:Object).put toStringKey (.data (.object tagId) true false true)
def scene (events : Trace) : World := ⟨[root,object 2,{},object 4,{},{}],events⟩
def noCall : Calls Trace := fun _ _ _ h => (.typeError,h)
def tagOps : Tagging.Operations Trace where
  realm := ⟨0,fun _ => none,fun s _ _ => s⟩
  brands := ⟨fun _ _ => false,fun _ _ => .ordinary⟩
  slots := fun _ _ => {}
  get h i k v := get noCall h i k v 2

theorem tag (b : Bool) (events : Trace) : Tagging.Describes tagOps (scene events)
    (.object (if b then 3 else 1)) (.normal (.primitive (.text (Item.object b).textual)),scene events) := by
  apply Tagging.sound
  cases b <;> rfl

def effect (h : World) (e : Event) := {h with extra:=h.extra ++ [e]}

def invoke (h : World) (fn self : V) (args : List V) : Option (Outcome Trace V) := do
  guard (args.isEmpty)
  match fn,self with
  | .object 2,.object 1 =>
    return (.normal (.primitive (.number (.ofNat 5))),effect h (.value false))
  | .object 4,.object 3 => return (.normal (.primitive (.big 5)),effect h (.value true))
  | .object 5,.object i =>
    let (r,t) ← Tagging.run tagOps h self
    return (r,effect t (.tag i))
  | _,_ => none

def conversion : Conversion.Operations Trace where
  get h i k := get noCall h i k (.object i) 2
  callable _ fn := decide (fn = .object 2 ∨ fn = .object 4 ∨ fn = .object 5)
  call := invoke

def codec : Strings.Codec := {Intl.Options.Range.codec with number:=NumberText.render}
def toPrimitive := Symbols.Constant.toPrimitive.id

def hint : Test → Option Conversion.Hint
  | .big => some .string
  | _ => none

def Item.out (which : Test) (x : Item) (sym : SymbolId) :=
  match x with
  | .object b =>
    match which with
    | .big => Objects.Value.primitive (.text x.textual)
    | _ => if b then Objects.Value.primitive (.big 5) else Objects.Value.primitive (.number (.ofNat 5))
  | _ => x.value sym

def Item.after (which : Test) (x : Item) (events : Trace) :=
  match x with
  | .object b => events ++ [if which = Test.big then Event.tag (if b then 3 else 1) else .value b]
  | _ => events

def Item.display (which : Test) (x : Item) : Text :=
  match x with
  | .object _ => if which = Test.big then x.textual else [53]
  | _ => x.textual

def Expected (which : Test) (x : Item) (prior : Symbols.Pool) :=
  let token := issued prior
  (∀ events, Conversion.Exotic.Converts conversion toPrimitive (scene events) (hint which)
    (x.value token.1) (.normal (x.out which token.1),scene (x.after which events))) ∧
  (if x = .symbol then which = Test.big ∧
      SymbolPrototype.descriptive (Symbols.description token.2 token.1) = x.display which
    else codec.asText (x.out which token.1) = some (.normal (x.display which)))

theorem converted (which : Test) (x : Item) (sym : SymbolId) (events : Trace) :
    Conversion.Exotic.Converts conversion toPrimitive (scene events) (hint which)
      (x.value sym) (.normal (x.out which sym),scene (x.after which events)) := by
  apply Conversion.Exotic.run_iff.mp
  cases x with
  | object b => cases which <;> cases b <;> rfl
  | _ => rfl

def admits (t : Test) (x : Item) :=
  match x with
  | .symbol | .object true => decide (t = Test.big)
  | _ => true

theorem fiveText : codec.asText (.primitive (.number (.ofNat 5))) = some (.normal [53]) := by kernel_rfl

theorem expected {t x prior} (ok : admits t x = true)
    (initial : Symbols.Earlier prior) : Expected t x prior := by
  refine ⟨converted _ _ _,?_⟩
  cases x with
  | symbol =>
    have desc := (fresh initial).string
    cases t with
    | big => exact ⟨rfl,desc⟩
    | _ => cases ok
  | object b =>
    cases t with
    | big => rfl
    | number | text =>
      cases b with
      | true => cases ok
      | false => exact fiveText
  | five => exact fiveText
  | decimal => exact (show codec.asText (.primitive (.number decimal)) =
      some (.normal (ascii "-1234567.89")) by kernel_rfl)
  | _ => rfl

end JsProof.Test262.IntlUnbox
