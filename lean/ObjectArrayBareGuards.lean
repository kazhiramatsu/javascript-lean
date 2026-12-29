import ObjectArrayBareBindings
import ObjectArrayDenseTrace

/-!
The Script thisArg passed to forEach is the global object. This is
separate from the bare method receiver. The dense literal lives at 0,
the installing callback at 4 and the global at 9. The global object
projection and next getter ID live in the heap's extra component.
Each callback performs the descriptor operation on that projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.ArrayBare.Guards
open ArrayCallback

abbrev State := Object × Nat

def encode : Key → Value
  | .string s => .primitive (.text s)
  | .symbol i => .symbol i

def decode : Value → Option Key
  | .primitive (.text s) => some (.string s)
  | .symbol i => some (.symbol i)
  | _ => none

theorem round (k : Key) : decode (encode k) = some k := by cases k <;> rfl

def body (h : Heap State) (req : Invocation) : Option (Outcome State Value) := do
  let x :: _ := req.args | none
  let k ← decode x
  let o ← Properties.define h.extra.1 k (getter h.extra.2)
  return (.normal .undef,{h with extra := (o,h.extra.2+1)})

def ops (call : Calls State) : Ops State where
  base := Dense.base call
  callable _ v := decide (v = .object 4)
  invoke h req := if req.callback = .object 4 ∧ req.thisArg = .object 9 then body h req else none
  allocate := fun _ _ _ => none
  create := fun _ _ _ _ => none

def request (mode : Bool) : Request :=
  ⟨.forEach,.object 0,.object 4,some ((TopLevel.Goal.script mode).thisValue 9)⟩

def loop (call : Calls State) (mode : Bool) (n : Nat) : Loop State :=
  ⟨ops call,request mode,0,n,none⟩

def app (k : Nat) (x : Value) : Invocation :=
  ⟨.object 4,.object 9,[x,indexValue k,.object 0]⟩

def events : Nat → List Key → List Event
  | _,[] => []
  | k,x::xs => ⟨k,.normal (some (encode x)),some (app k (encode x))⟩ :: events (k+1) xs

def world (xs : List Value) (o : Object) (f : Nat) : Heap State :=
  ⟨[Dense.buffer none xs],(o,f)⟩

variable {o u t : Object} {x : Key} {xs : List Value} {k f : Nat}

theorem prepared (call : Calls State) (mode : Bool) (bound : xs.length ≤ Arrays.maxLength) :
    prepare (ops call) (world xs o f) (request mode) =
      some (.normal (loop call mode xs.length),world xs o f) := by
  have node : (world xs o f).node 0 = some (Dense.buffer none xs) := rfl
  have found := (Dense.data call node (key := Assign.lengthKey) (x := indexValue xs.length)
    (w := true) (e := false) (c := false) rfl).2
  have got : (ops call).base.get (world xs o f) 0 Assign.lengthKey =
      some (.normal (indexValue xs.length),world xs o f) := found
  have cast : (ops call).base.convert (world xs o f) (indexValue xs.length) =
      some (.normal (ArraySearch.truncate (.ofNat xs.length)),world xs o f) := rfl
  rw [captured (i := 0) (t := world xs o f) rfl got cast,
    ArraySearch.length_nat (Nat.le_trans bound (by decide))]
  rw [ready]
  have yes : (ops call).callable (world xs o f) (request mode).callback = true := decide_eq_true rfl
  rw [ite_eq_left yes];rfl

theorem applied (call : Calls State)
    (ok : Properties.Applied o x (getter f) u) :
    (ops call).invoke (world xs o f) (app k (encode x)) =
      some (.normal .undef,world xs u (f+1)) := by
  rw [ops]
  dsimp only
  rw [ite_eq_left (show (app k (encode x)).callback = .object 4 ∧ (app k (encode x)).thisArg = .object 9 from ⟨rfl,rfl⟩)]
  simp only [body,app,round,Option.bind_eq_bind,Option.bind_some,world,Properties.define_iff.mpr ok]
  rfl

theorem tick (call : Calls State) (mode : Bool) (bound : xs.length ≤ Arrays.maxLength)
    (inside : k < xs.length) (hit : Arrays.slot (xs.map some) k = some (encode x))
    (ok : Properties.Applied o x (getter f) u) :
    (loop call mode xs.length).tick (world xs o f) {} k =
      some ⟨⟨k,.normal (some (encode x)),some (app k (encode x))⟩,
        .normal (.more {}),world xs u (f+1)⟩ := by
  have node : (world xs o f).node 0 = some (Dense.buffer none xs) := rfl
  have probe : (loop call mode xs.length).probe (world xs o f) k =
      some (.normal (some (encode x)),world xs o f) :=
    Dense.slot call 4 (fun _ => true) node bound inside hit
  have offset : (loop call mode xs.length).window.index k = k := Nat.zero_add _
  rw [Loop.tick]
  dsimp only
  rw [offset,probe]
  change (((ops call).invoke (world xs o f) (app k (encode x))).bind _).map _ = _
  rw [applied call ok];rfl

theorem visits (call : Calls State) (mode : Bool) (bound : xs.length ≤ Arrays.maxLength)
    {ys : List Key} (effects : Installed o f ys t)
    (left : Dense.Suffix xs k (ys.map encode)) :
    Visits (loop call mode xs.length) (world xs o f) {} k
      ⟨.normal .undef,world xs t (f+ys.length),events k ys⟩ := by
  induction effects generalizing k with
  | done =>
    have same : k = xs.length := left.1
    exact .done (Nat.not_lt.mpr (Nat.le_of_eq same.symm))
  | next applied _ ih =>
    obtain ⟨inside,hit,remaining⟩ := Dense.Suffix.next left
    rw [List.length_cons, Nat.add_succ, ← Nat.succ_add]
    exact .more inside (tick call mode bound inside hit applied) rfl (ih remaining)

theorem executes (call : Calls State) (mode : Bool)
    {keys : List Key} (bound : keys.length ≤ Arrays.maxLength) (effects : Installed o f keys t) :
    Executes (ops call) (world (keys.map encode) o f) (request mode)
      ⟨.normal .undef,world (keys.map encode) t (f+keys.length),events 0 keys⟩ := by
  have enough : (keys.map encode).length ≤ Arrays.maxLength := by rw [List.length_map];exact bound
  exact .ready (prepared call mode enough) (visits call mode enough effects (Dense.start _))

end JsProof.Objects.ArrayBare.Guards
