import ObjectArrayCallback
import ObjectArrayCreate

/-! ECMA-262 (2025) §23.1.3.15 on a dense, immutable array. This
specialization uses the ordinary HasProperty and Get rules for own
data. The callback uses only its first argument and either completes
normally with undefined or leaves this positive fragment. The full
callback machine still supplies index, receiver and thisArg. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.ArrayCallback.Dense

variable {S : Type}

def base (call : Calls S) : ArraySearch.Ops S where
  box := fun _ _ => none
  get h i k := Objects.get call h i k (.object i) 1
  has h i k := (search h i k 1).map (fun result => (.normal result.isSome,h))
  convert h v := match v with
    | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
    | _ => none

def ops (call : Calls S) (fn : ObjectId) (p : Value → Bool) : Ops S where
  base := base call
  callable _ v := decide (v = .object fn)
  invoke h req := match req.args with
    | x :: _ => if req.callback = .object fn ∧ p x = true then some (.normal .undef,h) else none
    | _ => none
  allocate := fun _ _ _ => none
  create := fun _ _ _ _ => none

def request (i fn : ObjectId) : Request := ⟨.forEach,.object i,.object fn,none⟩
def loop (call : Calls S) (i fn : ObjectId) (p : Value → Bool) (n : Nat) : Loop S :=
  ⟨ops call fn p,request i fn,i,n,none⟩

def event (i fn k : ObjectId) (x : Value) : Event :=
  ⟨k,.normal (some x),some ⟨.object fn,.undef,[x,indexValue k,.object i]⟩⟩

def events (i fn : ObjectId) : Nat → List Value → List Event
  | _,[] => []
  | k,x :: xs => event i fn k x :: events i fn (k+1) xs

def buffer (proto : Option ObjectId) (xs : List Value) :=
  Arrays.build proto xs.length (xs.map some)

variable {h : Heap S} {i fn k : ObjectId} {p : Value → Bool} {xs : List Value}
  {proto : Option ObjectId} {o : Object} {x : Value} {key : Key}

theorem data (call : Calls S) (node : h.node i = some o)
    (slot : o.own key = some (.data x w e c)) :
    (base call).has h i key = some (.normal true,h) ∧
      (base call).get h i key = some (.normal x,h) := by
  have known := Search.own (n := 0) node slot
  refine ⟨?_,get_iff.mp ⟨_,known,.data⟩⟩
  change (search h i key 1).map _ = _
  rw [search_iff.mp known];rfl

theorem prepared (call : Calls S) (fn : ObjectId) (p : Value → Bool)
    (node : h.node i = some (buffer proto xs)) (bound : xs.length ≤ Arrays.maxLength) :
    prepare (ops call fn p) h (request i fn) =
      some (.normal (loop call i fn p xs.length),h) := by
  have found := (data call node (key := Assign.lengthKey) (x := indexValue xs.length)
    (w := true) (e := false) (c := false) rfl).2
  have got : (ops call fn p).base.get h i Assign.lengthKey = some (.normal (indexValue xs.length),h) := found
  have cast : (ops call fn p).base.convert h (indexValue xs.length) =
      some (.normal (ArraySearch.truncate (.ofNat xs.length)),h) := rfl
  rw [captured (i := i) (t := h) rfl got cast,
    ArraySearch.length_nat (Nat.le_trans bound (by decide))]
  rw [ready]
  have yes : (ops call fn p).callable h (request i fn).callback = true := decide_eq_true rfl
  rw [ite_eq_left yes];rfl

theorem slot (call : Calls S) (fn : ObjectId) (p : Value → Bool)
    (node : h.node i = some (buffer proto xs)) (bound : xs.length ≤ Arrays.maxLength)
    (idx : k < xs.length) (hit : Arrays.slot (xs.map some) k = some x) :
    (loop call i fn p xs.length).probe h k = some (.normal (some x),h) := by
  have size : (xs.map some).length ≤ Arrays.maxLength := by rw [List.length_map];exact bound
  have own : (buffer proto xs).own (Assign.indexKey k) = some (Descriptor.fresh x) := by
    rw [buffer,Arrays.build_slot _ _ size (Nat.lt_of_lt_of_le idx bound),hit];rfl
  obtain ⟨present,read⟩ := data call node own
  change ((base call).has h i (Assign.indexKey k)).bind _ = _
  rw [present]
  change ((base call).get h i (Assign.indexKey k)).map _ = _
  rw [read];rfl

theorem tick (call : Calls S) (fn : ObjectId)
    (node : h.node i = some (buffer proto xs)) (bound : xs.length ≤ Arrays.maxLength)
    (idx : k < xs.length) (hit : Arrays.slot (xs.map some) k = some x)
    (yes : p x = true) :
    (loop call i fn p xs.length).tick h {} k =
      some ⟨event i fn k x,.normal (.more {}),h⟩ := by
  have offset : (loop call i fn p xs.length).window.index k = k := Nat.zero_add _
  rw [Loop.tick]
  dsimp only
  rw [offset,slot call fn p node bound idx hit]
  have invoke : (ops call fn p).invoke h ⟨.object fn,.undef,[x,indexValue k,.object i]⟩ =
      some (.normal .undef,h) := ite_eq_left ⟨rfl,yes⟩
  change (((ops call fn p).invoke h ⟨.object fn,.undef,[x,indexValue k,.object i]⟩).bind _).map _ = _
  rw [invoke];rfl

end JsProof.Objects.ArrayCallback.Dense
