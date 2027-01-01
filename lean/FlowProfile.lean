import FlowCompare
import FlowCallbackProgram
import ObjectArrayCallback

/-!
Run Flow's array program with a Test262 profile's primitive operations.
The state also stores an independent log. Most recent events come first,
so recording the next observation has constant cost. Only invocation is
a request. The other primitives read and update the shared heap directly.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Callback.Profile
open Observation (exit record)
open Objects (Completion Outcome)
open Objects.ArrayCallback (Ops Progress Control Event Trail Tick)

abbrev Call := Objects.ArrayCallback.Invocation
abbrev Input := Objects.ArrayCallback.Request
abbrev Store (S : Type) := Objects.Heap S

structure State (S : Type) where
  heap : Store S
  log : List Event := []

abbrev Task (S A : Type) := Job (State S) Call A

variable {S A B C D : Type}

def lift (op : Store S → Option (Outcome S A)) : Task S A :=
  .action (fun s => (op s.heap).map fun r => (exit id r.1,{s with heap := r.2}))
    "unsupported profile operation"

def machine (ops : Ops S) : System (State S) Call Reply where
  expand := fun c => lift (fun h => ops.invoke h c)

def note (l : Loop) (p : Progress) (k : Nat) (slot : Exit (Option Val)) :
    Plan (State S) Call Reply Unit :=
  match record slot with
  | none => .blocked "unrepresentable probe completion"
  | some v => .read fun s => .write {s with log := ⟨k,v,l.plan p k v⟩ :: s.log} (.done ())

def hooks (ops : Ops S) : Effects (State S) Call where
  box := fun v => lift (fun h => Objects.ArraySearch.toObject ops.base h v)
  get := fun i k => lift (fun h => ops.base.get h i k)
  has := fun i k => lift (fun h => ops.base.has h i k)
  convert := fun x => lift (fun h => ops.base.convert h x)
  callable := fun x => .read (fun s => .done (ops.callable s.heap x))
  invoke := Plan.send
  allocate := fun i n => lift (fun h => ops.allocate h i n)
  create := fun i k x => lift (fun h => ops.create h i k x)
  observe := note

def pack (f : B → A) (log : List Event) (r : Outcome S B) : Exit A × State S :=
  (exit f r.1,⟨r.2,log⟩)

/-- This stage makes no index observation. It can change the heap. -/
def Flat (ops : Ops S) (h : Store S) (plan : Task S A)
    (ref : Option (Outcome S B)) (f : B → A) : Prop :=
  ∀ log, Corresponds (machine ops) ⟨h,log⟩ plan ref (pack f log)

variable {ops : Ops S} {h : Store S} {a : A} {b : B}
  {f : B → A} {g : D → C} {act : Task S A} {obs : Option (Outcome S B)}

theorem Flat.operation (op : Store S → Option (Outcome S A)) :
    Flat ops h (lift op) (op h) id := by
  intro log
  apply Corresponds.exact_iff.mpr
  intro x t
  exact Runs.action_iff

theorem Flat.invoke (call : Call) :
    Flat ops h (.send call) (ops.invoke h call) id := by
  intro log
  have step := Flat.operation (ops := ops) (h := h) (fun u => ops.invoke u call) log
  apply Corresponds.exact_iff.mpr
  intro x t
  rw [Runs.send_iff]
  exact ⟨fun once => (Corresponds.exact_iff.mp step _ _).mp once.2,
    fun eq => ⟨trivial,(Corresponds.exact_iff.mp step _ _).mpr eq⟩⟩

theorem Flat.pure (same : a = f b) :
    Flat ops h (Algorithm.pure a) (some (.normal b,h)) f := by
  cases same
  exact fun _ => .pure rfl

theorem Flat.typeError : Flat ops h (Algorithm.stop .typeError) (some (.typeError,h)) f :=
  fun _ => .pure rfl

theorem Flat.bind {k : A → Task S C} {ref : B → Store S → Option (Outcome S D)}
    (first : Flat ops h act obs f)
    (tail : ∀ x u, Flat ops u (k (f x)) (ref x u) g) :
    Flat ops h (Algorithm.bind act k) (obs.bind fun o => o.bind ref) g := by
  intro log
  apply (first log).bind
  rintro ⟨res,u⟩ _
  cases res with
  | normal x => exact tail x u log
  | typeError | throwValue => exact .pure rfl

theorem Flat.map {k : A → C} {ref : B → D}
    (first : Flat ops h act obs f) (same : ∀ x, k (f x) = g (ref x)) :
    Flat ops h (Algorithm.bind act fun x => Algorithm.pure (k x)) (obs.map (Outcome.map ref)) g := by
  intro log
  rw [show obs.map (Outcome.map ref) = obs.bind (fun o => some (o.map ref)) by cases obs <;> rfl]
  apply (first log).bind
  rintro ⟨res,u⟩ _
  cases res with
  | normal x =>
    apply Corresponds.pure
    exact Prod.ext (congrArg Except.ok (same x).symm) rfl
  | typeError | throwValue => exact .pure rfl

end JsProof.Flow.Callback.Profile
