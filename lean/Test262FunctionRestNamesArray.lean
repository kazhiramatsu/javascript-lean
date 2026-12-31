import Test262FunctionRestNamesNumber
import ObjectArrayJoinDispatch
import ObjectExoticPrimitive
import Test262SymbolIdentity

/-! A new rest array contains the actual arguments beyond the fixed portion. Object.prototype.valueOf returns the receiver. The Array prototype supplies toString and the standard join. No symbols are installed on this prototype chain. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionRestNames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Negative
open Negative.Bindings (Parameter Definition)
open GeneratorMeta (unpack)
open JsProof.Test262.Runtime (Lexeme Tokens)

def obj : Object :=
  {properties := [(Conversion.valueOfKey, .data (.object 3) true false true)]}

def proto : Object :=
  {prototype := some 0, properties := [
    (Conversion.toStringKey,.data (.object 4) true false true),
    (ArrayJoin.joinKey,.data (.object 5) true false true)]}

def init (xs : List Nat) : Option Store := do
  let a ← Arrays.literal (some 1) (xs.map fun n => some (num n))
  return ⟨[obj,proto,a,{},{},{},{}],()⟩

def Created (xs : List Nat) (h : Store) :=
  ∃ a, Arrays.literal (some 1) (xs.map fun n => some (num n)) = some a ∧
    h = ⟨[obj,proto,a,{},{},{},{}],()⟩

theorem created {xs h} (ok : init xs = some h) : Created xs h := by
  unfold init at ok
  obtain ⟨a,hit,r⟩ := unpack ok
  cases r
  exact ⟨_,hit,rfl⟩

def lookup (h : Store) (i : ObjectId) (k : Key) :=
  Objects.get FunctionSurface.call h i k (.object i) 4

def base : ArraySearch.Ops Unit where
  get := lookup
  has _ _ _ := none
  box _ _ := none
  convert h v := match v with
    | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
    | _ => none

def text (h : Store) : V → Option (Outcome Unit Text)
  | .primitive (.number n) => do return (.normal (← render n),h)
  | _ => none

theorem text_number (h n) :
    text h (num n) = ((NumberText.render (.ofNat n)).map fun t => (.normal t,h)) := by
  change (render (.ofNat n) >>= fun t => some (Completion.normal t,h)) = _
  rw [rendered]
  cases NumberText.render (.ofNat n) <;> rfl

def joining : ArrayJoin.Ops Unit := ⟨base,text⟩
def join (h : Store) (v : V) := ArrayJoin.invoke joining h v .undef 8

def callable (_ : Store) : V → Bool
  | .object 3 | .object 4 | .object 5 => true
  | _ => false

def dispatch : ArrayJoin.Dispatch Unit := {
  base := base
  callable := callable
  call := fun h f self args =>
    match f,args with
    | .object 5,[] => (join h self).map (Outcome.map fun s => .primitive (.text s))
    | _,_ => none
  intrinsic := .object 6
}

def operations : Conversion.Operations Unit := {
  get := lookup
  callable := callable
  call := fun h f self args =>
    match f,args with
    | .object 3,[] => some (.normal self,h)
    | .object 4,[] => ArrayJoin.stringify dispatch h self
    | _,_ => none
}

def sym := Symbols.Constant.toPrimitive.id
def convert (h : Store) := Conversion.Exotic.run operations sym h none (.object 2)

end JsProof.Test262.FunctionRestNames
