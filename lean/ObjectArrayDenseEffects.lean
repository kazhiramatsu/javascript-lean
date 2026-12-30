import ObjectArrayDenseTrace

/-!
Lift normal forEach callbacks over an immutable dense receiver to the
actual heap-threaded callback machine. Their effects may allocate fresh
objects and modify host state. A proof that each existing object survives
lets the next visit perform ordinary HasProperty and Get on the new heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.ArrayCallback.Dense.Effects
variable {S : Type}

abbrev Body (S : Type) := Heap S → Invocation → Option (Outcome S Value)

def ops (call : Calls S) (fn : ObjectId) (body : Body S) : Ops S :=
  {Dense.ops call fn (fun _ => true) with invoke:=body}

def loop (call : Calls S) (i fn : ObjectId) (body : Body S) (n : Nat) : Loop S :=
  ⟨ops call fn body,request i fn,i,n,none⟩

def args (i fn k : Nat) (x : Value) : Invocation :=
  ⟨.object fn,.undef,[x,indexValue k,.object i]⟩

def Keeps (h t : Heap S) := ∀ {i o}, h.node i = some o → t.node i = some o

inductive TrailFor (body : Body S) (i fn : Nat) :
    Nat → List Value → Heap S → Heap S → Prop where
  | done : TrailFor body i fn k [] h h
  | step : body h (args i fn k x) = some (.normal value,t) → Keeps h t →
      TrailFor body i fn (k+1) xs t u → TrailFor body i fn k (x::xs) h u

variable {h t u : Heap S} {i fn k : Nat} {proto : Option ObjectId}
  {body : Body S} {xs ys : List Value} {x value : Value}

theorem TrailFor.keeps (ok : TrailFor body i fn k xs h t) : Keeps h t := by
  intro j o node
  induction ok with
  | done => exact node
  | step _ saved _ ih => exact ih (saved node)

theorem prepared (call : Calls S) (fn : ObjectId) (body : Body S)
    (node : h.node i = some (buffer proto xs)) (bound : xs.length ≤ Arrays.maxLength) :
    prepare (ops call fn body) h (request i fn) =
      some (.normal (loop call i fn body xs.length),h) := by
  have measure := (data call node (key:=Assign.lengthKey) (x:=indexValue xs.length)
    (w:=true) (e:=false) (c:=false) rfl).2
  have found : (ops call fn body).base.get h i Assign.lengthKey =
      some (.normal (indexValue xs.length),h) := measure
  have cast : (ops call fn body).base.convert h (indexValue xs.length) =
      some (.normal (ArraySearch.truncate (.ofNat xs.length)),h) := rfl
  rw [captured (i:=i) (t:=h) rfl found cast,ArraySearch.length_nat (Nat.le_trans bound (by decide))]
  exact no_allocation (decide_eq_true (show Value.object fn = .object fn from rfl)) rfl

theorem tick (call : Calls S) (node : h.node i = some (buffer proto xs))
    (bound : xs.length ≤ Arrays.maxLength) (idx : k < xs.length)
    (hit : Arrays.slot (xs.map some) k = some x)
    (ran : body h (args i fn k x) = some (.normal value,t)) :
    (loop call i fn body xs.length).tick h {} k =
      some ⟨event i fn k x,.normal (.more {}),t⟩ := by
  let q := loop call i fn body xs.length
  have read : q.probe h k = some (.normal (some x),h) :=
    slot call fn (fun _ => true) node bound idx hit
  have index : q.window.index k = k := Nat.zero_add _
  apply tick_iff.mpr
  rw [index]
  refine ⟨_,read,?_,rfl⟩
  change q.present h {} k x = _
  exact callback_returns (call:=args i fn k x) rfl ran

theorem visits (call : Calls S) (node : h.node i = some (buffer proto xs))
    (bound : xs.length ≤ Arrays.maxLength) (left : Suffix xs k ys)
    (done : TrailFor body i fn k ys h t) :
    Visits (loop call i fn body xs.length) h {} k ⟨.normal .undef,t,events i fn k ys⟩ := by
  induction done with
  | done =>
    have atEnd : _ = xs.length := left.1
    exact .done (Nat.not_lt.mpr (Nat.le_of_eq atEnd.symm))
  | step ran kept _ ih =>
    obtain ⟨inBounds,here,later⟩ := left.next
    exact .more inBounds (tick call node bound inBounds here ran) rfl (ih (kept node) later)

theorem executes (call : Calls S) (node : h.node i = some (buffer proto xs))
    (bound : xs.length ≤ Arrays.maxLength) (done : TrailFor body i fn 0 xs h t) :
    Executes (ops call fn body) h (request i fn) ⟨.normal .undef,t,events i fn 0 xs⟩ :=
  .ready (prepared call fn body node bound) (visits call node bound (start _) done)

theorem runs (call : Calls S) (node : h.node i = some (buffer proto xs))
    (bound : xs.length ≤ Arrays.maxLength) (done : TrailFor body i fn 0 xs h t) :
    run (ops call fn body) h (request i fn) xs.length =
    some ⟨.normal .undef,t,events i fn 0 xs⟩ :=
  run_iff.mpr ⟨executes call node bound done,Nat.le_of_eq (count ..)⟩

end JsProof.Objects.ArrayCallback.Dense.Effects
