import ObjectArrayCallback

/-! ECMA-262 (2025) §23.1.3.15 on a fixed dense array. At a visit
the cursor contains exactly the not-yet-visited suffix. The receiver,
callback, thisArg, arguments, and indexed HasProperty and Get keys
are checked against the existing ArrayCallback machine. The callback
may change arbitrary external state but cannot change the input array. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.DenseForEach
open Values ArrayCallback

variable {S : Type}

abbrev Body (S : Type) := Nat → Datum → S → Option S

structure Cursor (S : Type) where
  measuring : Bool
  position : Nat
  remaining : List Datum
  state : S

def heap (p : Nat) (xs : List Datum) (s : S) (measuring := false) : Heap (Cursor S) :=
  ⟨[],⟨measuring,p,xs,s⟩⟩

def request : Request := ⟨.forEach,.object 0,.object 1,none⟩

def invocation (i : Nat) (x : Datum) : Invocation :=
  ⟨.object 1,.undef,[.primitive x,indexValue i,.object 0]⟩

def event (i : Nat) (x : Datum) : Event :=
  ⟨i,.normal (some (.primitive x)),some (invocation i x)⟩

def events : Nat → List Datum → List Event
  | _,[] => []
  | i,x :: xs => event i x :: events (i+1) xs

theorem count : (events i xs).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

def read (h : Heap (Cursor S)) (i : ObjectId) (key : Key) :
    Option (Outcome (Cursor S) Value) :=
  let c := h.extra
  if c.measuring then
    if i = 0 ∧ key = Assign.lengthKey then
      some (.normal (indexValue c.remaining.length),heap c.position c.remaining c.state)
    else none
  else if i = 0 ∧ key = Assign.indexKey c.position then
    match c.remaining with
    | x :: _ => some (.normal (.primitive x),h)
    | [] => none
  else none

def present (h : Heap (Cursor S)) (i : ObjectId) (key : Key) :
    Option (Outcome (Cursor S) Bool) :=
  if i = 0 ∧ key = Assign.indexKey h.extra.position then
    some (.normal (!h.extra.remaining.isEmpty),h)
  else none

def convert (h : Heap (Cursor S)) : Value → Option (Outcome (Cursor S) ArraySearch.Offset)
  | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
  | _ => none

def invoke (f : Body S) (h : Heap (Cursor S)) (call : Invocation) :
    Option (Outcome (Cursor S) Value) := do
  let x :: tail := h.extra.remaining | none
  let i := h.extra.position
  guard (call = invocation i x)
  let s ← f i x h.extra.state
  return (.normal .undef,heap (i+1) tail s)

def ops (f : Body S) : Ops (Cursor S) where
  base := ⟨fun _ _ => none,read,present,convert⟩
  callable _ v := decide (v = .object 1)
  invoke := invoke f
  allocate _ _ _ := none
  create _ _ _ _ := none

def loop (f : Body S) (n : Nat) : Loop (Cursor S) := ⟨ops f,request,0,n,none⟩

inductive Traversed (f : Body S) : Nat → List Datum → S → S → Prop where
  | nil : Traversed f p [] s s
  | cons : f p x s = some t → Traversed f (p+1) xs t u → Traversed f p (x :: xs) s u

variable {f : Body S} {s t u : S} {xs : List Datum} {n p : Nat} {x : Datum}

theorem prepared (f : Body S) (s : S) (safe : xs.length ≤ ArraySearch.limit) :
    prepare (ops f) (heap 0 xs s true) request =
      some (.normal (loop f xs.length),heap 0 xs s) := by
  have boxed : ArraySearch.toObject (ops f).base (heap 0 xs s true) request.receiver =
      some (.normal 0,heap 0 xs s true) := rfl
  have length : (ops f).base.get (heap 0 xs s true) 0 Assign.lengthKey =
      some (.normal (indexValue xs.length),heap 0 xs s) := by
    exact rfl
  have measured : (ops f).base.convert (heap 0 xs s) (indexValue xs.length) =
      some (.normal (.natural xs.length),heap 0 xs s) := by
    change some (Completion.normal (ArraySearch.truncate (.ofNat xs.length)),heap 0 xs s) = _
    rw [ArraySearch.trunc_nat (Nat.le_trans safe (by decide))]
  rw [captured boxed length measured,ArraySearch.toLength,Nat.min_eq_left safe]
  rfl

theorem probe (f : Body S) (n p : Nat) (x : Datum) (xs : List Datum) (s : S) :
    (loop f n).probe (heap p (x :: xs) s) p =
      some (.normal (some (.primitive x)),heap p (x :: xs) s) := by
  have has : (ops f).base.has (heap p (x :: xs) s) 0 (Assign.indexKey p) =
      some (.normal true,heap p (x :: xs) s) := by
    change present _ _ _ = _
    rw [present,ite_eq_left ⟨rfl,rfl⟩]
    rfl
  have got : (ops f).base.get (heap p (x :: xs) s) 0 (Assign.indexKey p) =
      some (.normal (.primitive x),heap p (x :: xs) s) := by
    change read (heap p (x :: xs) s) 0 (Assign.indexKey p) = _
    dsimp only [read,heap]
    rw [ite_eq_right (by decide : false ≠ true),ite_eq_left ⟨rfl,rfl⟩]
  change ArraySearch.probe (ops f).base .indexOf _ 0 p = _
  dsimp only [ArraySearch.probe]
  rw [has]
  dsimp only [Option.bind,Outcome.bind]
  rw [ArraySearch.read,got];rfl

theorem tick (n : Nat) (done : f p x s = some t) :
    (loop f n).tick (heap p (x :: xs) s) {} p =
      some ⟨event p x,.normal (.more {}),heap (p+1) xs t⟩ := by
  have call : (ops f).invoke (heap p (x :: xs) s) (invocation p x) =
      some (.normal .undef,heap (p+1) xs t) := by
    change invoke f (heap p (x :: xs) s) (invocation p x) = _
    dsimp only [invoke,heap,guard]
    rw [ite_eq_left rfl]
    dsimp only [Bind.bind,Option.bind]
    rw [done];rfl
  have index : (loop f n).window.index p = p := Nat.zero_add p
  rw [tick_iff,index]
  refine ⟨_,probe f n p x xs s,?_,rfl⟩
  change ((ops f).invoke (heap p (x :: xs) s) (invocation p x)).bind _ = _
  rw [call];rfl

theorem Traversed.visits (ok : Traversed f p xs s u) (endAt : p + xs.length = n) :
    Visits (loop f n) (heap p xs s) {} p ⟨.normal .undef,heap n [] u,events p xs⟩ := by
  induction ok with
  | @nil i s =>
    change i = n at endAt
    subst n
    exact .done (Nat.lt_irrefl _)
  | @cons i x s t xs u one _ ih =>
    rw [List.length_cons,Nat.add_succ] at endAt
    have below : i < n := endAt ▸ Nat.lt_succ_of_le (Nat.le_add_right _ _)
    have remaining : i+1+xs.length = n := by rw [Nat.succ_add];exact endAt
    exact .more below (tick n one) rfl (ih remaining)

theorem Traversed.executed (ok : Traversed f 0 xs s u) (safe : xs.length ≤ ArraySearch.limit) :
    Executes (ops f) (heap 0 xs s true) request
      ⟨.normal .undef,heap xs.length [] u,events 0 xs⟩ :=
  .ready (prepared _ _ safe) (ok.visits (Nat.zero_add _))

end JsProof.Objects.DenseForEach
