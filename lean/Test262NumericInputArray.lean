import Test262NumericGlobalsAPI
import ObjectArrayJoinDispatch
import ObjectArrayCreate
import Test262NumberText
import Test262Reflexivity

/-!
The singleton array path executes OrdinaryToPrimitive, inherited valueOf, Array.prototype.toString, Get(join), Array.prototype.join and StringNumericLiteral. Only 1, Infinity and NaN are admitted as elements, with unique standard spellings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericInput
open JsProof.Values JsProof.Objects
open JsProof.Test262.NumericGlobals (Predicate Invoked V)
open JsProof.Objects.Conversion (valueOfKey toStringKey)

abbrev Store := Heap Unit

inductive Lane where
  | one | infinity | nan
  deriving Repr, DecidableEq, Lean.ToExpr

def Lane.n : Lane → Number
  | .one => .ofNat 1
  | .infinity => .posInfinity
  | .nan => .nan

def Lane.text : Lane → Text
  | .one => [49]
  | .infinity => [73,110,102,105,110,105,116,121]
  | .nan => [78,97,78]

def singleton (x : Lane) : Store :=
  let op : Object := {properties := [(valueOfKey,.data (.object 2) true false true)]}
  let ap : Object := {prototype := some 0,properties :=
    [(toStringKey,.data (.object 3) true false true),(ArrayJoin.joinKey,.data (.object 4) true false true)]}
  let a := Arrays.build (some 1) 1 [some (.primitive (.number x.n))]
  ⟨[op,ap,{}, {}, {},a],()⟩

def never : Calls Unit := fun _ _ _ h => (.typeError,h)
def read (h : Store) (i : ObjectId) (k : Key) := get never h i k (.object i) 3

def base : ArraySearch.Ops Unit where
  box := fun _ _ => none
  get := read
  has := fun _ _ _ => none
  convert h v := do
    let .primitive (.number n) := v | none
    return (.normal (ArraySearch.truncate n),h)

def codec : Strings.Codec := ⟨NumberText.render,fun _ => none,NumericText.toNumber⟩
def join : ArrayJoin.Ops Unit :=
  ⟨base,fun h v => (codec.asText v).map fun c => (c,h)⟩

def callable (_h : Store) : V → Bool
  | .object 2 | .object 3 | .object 4 => true
  | _ => false

def dispatch : ArrayJoin.Dispatch Unit where
  base := base
  callable := callable
  intrinsic := .object 6
  call h f v args := do
    guard (f = .object 4 ∧ args = [])
    let ready ← ArrayJoin.invoke join h v .undef 1
    return ready.map fun s => Objects.Value.primitive (.text s)

def conversion : Conversion.Operations Unit where
  get := read
  callable := callable
  call h f v args := do
    guard args.isEmpty
    match f with
    | .object 2 => return (.normal v,h)
    | .object 3 => ArrayJoin.stringify dispatch h v
    | _ => none

def ops : Strings.Ops Unit := ⟨codec,conversion,0,fun _ _ => none⟩

structure Joined (x : Lane) : Prop where
  method : Get never (singleton x) 5 ArrayJoin.joinKey (.object 5) 3
    (.normal (.object 4),singleton x)
  printer : NumberText.render x.n = some x.text
  selected : ArrayJoin.Stringifies dispatch (singleton x) (.object 5)
    (.normal (.primitive (.text x.text)),singleton x)
  executed : ∃ count, ArrayJoin.Executes join (singleton x) (.object 5) .undef
    (.normal x.text,singleton x) count ∧ count ≤ 1
  primitive : Conversion.Exotic.Converts conversion 0 (singleton x) (some .number) (.object 5)
    (.normal (.primitive (.text x.text)),singleton x)
  parse : NumericText.Converts x.text x.n

theorem joined (x : Lane) : Joined x := by
  refine ⟨get_iff.mpr ?_,?_,ArrayJoin.stringify_iff.mp ?_,ArrayJoin.invoke_iff.mp ?_,
    Conversion.Exotic.run_iff.mp ?_,(NumericText.toNumber_iff ..).mp ?_⟩ <;> cases x <;> kernel_rfl

theorem from_array (x : Lane) (p : Predicate) :
    Invoked ops p (singleton x) [.object 5] (.normal (p.inspect x.n),singleton x) := by
  apply NumericGlobals.Invoked.normal
  refine .value (x := .primitive (.text x.text)) (joined x).primitive ?_
  change (NumericText.toNumber x.text).map Objects.Completion.normal = some (.normal x.n)
  rw [(NumericText.toNumber_iff ..).mpr (joined x).parse]; rfl

end JsProof.Test262.NumericInput
