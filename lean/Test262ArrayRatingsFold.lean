import Test262ArrayRatingsRealm
import Test262ArrayRatingsReduce

/-!
The ordinary reduce machine passes the current accumulator, element,
index and receiver to its callback. The callback performs a data read
of the element's name before applying the string arithmetic.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayRatings
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ArraySort.Ratings (Grade group buckets ranked stable_payload sortedRows entry stamp lookup
  address gradeOf identity_preserved unique_permutation)

open ArrayCallback.Dense (buffer)
open ArraySort.Dense (Shape Framed Filled)
open Assign (lengthKey indexKey)

open ArrayCallback (Ops Request Progress Event Loop Invocation Visits Executes indexValue)
open ArrayCallback.Dense (base data)

def appendName (compact : Bool) (s name : Text) : Text :=
  if compact then
    let letter := name.take 1
    if finalUnit s = letter then s else s ++ letter
  else s ++ name

def progress (s : Text) : Progress := {accumulator:=some (value s)}
def invoke (f k : Nat) (s : Text) (x : V) : Invocation :=
  ⟨.object f,.undef,[value s,x,indexValue k,.object 0]⟩

def callback (call : Calls Unit) (f : Nat) (compact : Bool)
    (h : Memory) (req : Invocation) : Option (Outcome Unit V) := do
  guard (decide (req.callback = .object f ∧ req.thisArg = .undef))
  let [.primitive (.text s),.object i,_,.object 0] := req.args | none
  let (.normal (.primitive (.text text)),t) ← (base call).get h i nameKey | none
  return (.normal (value (appendName compact s text)),t)

def foldOps (call : Calls Unit) (f : Nat) (compact : Bool) : Ops Unit where
  base := base call
  callable _ v := decide (v = .object f)
  invoke := callback call f compact
  allocate _ _ _ := none
  create _ _ _ _ := none

def foldRequest (f : Nat) : Request := ⟨.reduce,.object 0,.object f,some (value [])⟩
def loop (call : Calls Unit) (f n : Nat) (compact : Bool) : Loop Unit :=
  ⟨foldOps call f compact,foldRequest f,0,n,none⟩

variable {h : Memory} {rows : List Row} {pos : Nat} {r : Row}

theorem begin (call : Calls Unit) (f n : Nat) (compact : Bool) (shape : Shape h 0 n) :
    ArrayCallback.prepare (foldOps call f compact) h (foldRequest f) =
      some (.normal (loop call f n compact),h) := by
  obtain ⟨small,o,node,len,_⟩ := shape
  have get : (foldOps call f compact).base.get h 0 lengthKey =
      some (.normal (indexValue n),h) := (data call node len).2
  have number : (foldOps call f compact).base.convert h (indexValue n) =
      some (.normal (ArraySearch.truncate (.ofNat n)),h) := rfl
  rw [ArrayCallback.captured (i:=0) (t:=h) rfl get number,
    ArraySearch.length_nat (Nat.le_trans small (by decide)),ArrayCallback.ready]
  have valid : (foldOps call f compact).callable h (foldRequest f).callback = true :=
    decide_eq_true rfl
  rw [ite_eq_left valid];rfl

theorem called (call : Calls Unit) (f k : Nat) (compact : Bool) (s : Text)
    (items : Members h rows) (seen : ArraySort.Ratings.lookup rows pos = some r) :
    callback call f compact h (invoke f k s (.object (pos+1))) =
      some (.normal (value (step compact s r)),h) := by
  have get : (base call).get h (pos+1) nameKey = some (.normal (value r.name),h) :=
    (data call (items pos r seen) (w:=true) (e:=true) (c:=true) rfl).2
  unfold callback
  have valid : decide ((invoke f k s (.object (pos+1))).callback = .object f ∧
      (invoke f k s (.object (pos+1))).thisArg = Value.undef) = true := decide_eq_true ⟨rfl,rfl⟩
  rw [valid]
  refine repack (x:=()) rfl ?_
  exact repack get rfl

def event (f k : Nat) (s : Text) (x : V) : Event :=
  ⟨k,.normal (some x),some (invoke f k s x)⟩

theorem tick (call : Calls Unit) (f k n : Nat) (compact : Bool) (s : Text)
    (items : Members h rows) (seen : ArraySort.Ratings.lookup rows pos = some r)
    (read : ArraySort.Dense.field h 0 k = some (.fresh (.object (pos+1)))) :
    (loop call f n compact).tick h (progress s) k =
      some ⟨event f k s (.object (pos+1)),.normal (.more (progress (step compact s r))),h⟩ := by
  obtain ⟨o,cell,hit⟩ := Assign.bind_some_iff.mp read
  obtain ⟨found,get⟩ := data call cell hit
  have offset : (loop call f n compact).window.index k = k := Nat.zero_add _
  have probe : (loop call f n compact).probe h k = some (.normal (some (.object (pos+1))),h) := by
    change ((base call).has h 0 (indexKey k)).bind _ = _
    rw [found]
    change ((base call).get h 0 (indexKey k)).map _ = _
    rw [get];rfl
  rw [Loop.tick]
  dsimp only
  rw [offset,probe]
  change ((callback call f compact h (invoke f k s (.object (pos+1)))).bind _).map _ = _
  rw [called call f k compact s items seen]
  rfl
end JsProof.Test262.ArrayRatings
