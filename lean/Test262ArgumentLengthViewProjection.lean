import Test262ArgumentLengthViewObject

/-! Ordinary projection of Object.prototype, the callee or thrower, Array.prototype.values, Array.prototype.join and the arguments object and the function targeted by apply. The only observable inherited keys are length and decimal indices, absent on the fresh prototype. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentLengthView
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)

def subject : ObjectId := 4
def joinId : ObjectId := 3
def heap (o : Object) : Store :=
  ⟨[{}, {prototype := some 0}, {prototype := some 0}, {prototype := some 0}, o, {prototype := some 0}],()⟩

def inert : Calls Unit := fun _ _ _ h => (.typeError,h)

def ops : ArraySearch.Ops Unit := ArraySearch.ordinary inert
  (fun _ _ => none)
  fun h v => match v with
    | .primitive (.number x) => some (.normal (ArraySearch.truncate x),h)
    | _ => none

def getFrom (o : Object) (k : Key) (v : V) :=
  Get inert (heap o) subject k (.object subject) (heap o).nodes.length (.normal v,heap o)

theorem fetched {o k v} :
    ops.get (heap o) subject k = some (.normal v,heap o) ↔ getFrom o k v := get_iff.symm

theorem lookup {o : Object} {k v w e c} (own : o.own k = some (.data v w e c)) :
    getFrom o k v := ⟨_,.own rfl own,.data⟩

theorem missing {o : Object} {k} (absent : o.own k = none) (link : o.prototype = some 0) :
    getFrom o k .undef :=
  ⟨_,.parent rfl absent link (.missing rfl rfl rfl),.absent⟩

theorem observed (strict xs n) :
    getFrom (changed strict xs n) lengthKey (num n) := lookup (overwritten ..)

def peek (xs : List V) (i : Nat) := (Arguments.atIndex xs i).getD .undef

theorem readIndex (strict xs n k) (small : xs.length ≤ Arrays.maxLength) (valid : k < Arrays.maxLength) :
    getFrom (changed strict xs n) (indexKey k) (peek xs k) := by
  have item := index strict xs n k small valid
  unfold peek
  cases value : Arguments.atIndex xs k with
  | none =>
    rw [value] at item
    exact missing item (inherited ..)
  | some v =>
    rw [value] at item
    exact lookup item

end JsProof.Test262.ArgumentLengthView
