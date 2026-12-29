import Test262GeneratorResourceQueue

/-!
The client awaits the first next and releases an initially pending
promise only after checking the second suspension. Both variants of
await using allocate a promise before invoking the user code. The
method in the direct variant is itself an async method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorResource
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Generator.Scope (Boundary Saved)
open ModuleResource (Mode ops)
open Resources (Entry Invocation)
open AsyncGeneratorRequests (Buffer)
open AsyncGeneratorQueue (Response)
open AsyncGeneratorBrand (Phase)

def mainId := 0
def releaseId := 1
def privatePromise := 4

def begin (m : Mode) (b : Bool) : Option Actor := do
  let fresh : Actor := {fr:=initial m.symbol b}
  let s ← fresh.alloc.alloc.mark
  let t ← s.issue
  let fr ← capture m.kind t.fr
  let fr ← suspend .suspendAwait fr
  -- Bare yield goes through Yield(undefined), including Await.
  let u ← ({t.alloc with fr} : Actor).settle t.fresh undefined
  let v ← u.listen t.fresh .yielded
  let w ← v.listen s.fresh (.first s.fresh)
  w.alloc.listen mainId (.report w.fresh)

def beginSecond (s : Actor) : Option Actor := do
  let h ← s.mark
  let t ← h.issue
  let fr ← suspend .suspendAwait t.fr
  let u ← ({t with fr} : Actor).listen releaseId .released
  let v ← u.mark
  let w ← v.settle releaseId undefined
  w.listen h.fresh (.last h.fresh)

def route : Mode → Resources.Pending V
  | .direct => .ok (.object privatePromise)
  | _ => .ok .undef

def close (m : Mode) (assigned : Bool) (s : Actor) : Option Actor := do
  match m.kind with
  | .sync =>
    let fr ← leave m assigned s.fr
    ({s with fr} : Actor).send true
  | .async =>
    let t := s.alloc
    let fr ← leave m assigned t.fr
    let .awaitValue (.ok result) := Resources.reply (m = .adapted) (route m) | none
    guard (result = if m = .adapted then .undef else .object privatePromise)
    let u ← ({t with fr} : Actor).settle s.fresh undefined
    u.listen s.fresh .disposed

def resumedExit (s : Actor) : Option Actor := do
  let (cursor,h) := Resources.continueWith 2 {todo:=[]} (.ok .undef) true s.fr.heap
  let .done (.ok (.primitive .undef)) := Resources.next cursor | none
  ({s with fr:={s.fr with heap:=h}} : Actor).send true

def fire (m : Mode) (v : Bool) (s : Actor) (job : Job) : Option Actor := do
  match job with
  | (.yielded,.fulfilled (.scalar .undef)) =>
    let fr ← suspend .suspendYield s.fr
    ({s with fr} : Actor).send false
  | (.first id,r) =>
    guard (r = (answer false).result id)
    beginSecond s
  | (.released,.fulfilled (.scalar .undef)) => close m v s
  | (.disposed,.fulfilled (.scalar .undef)) => resumedExit s
  | (.last id,r) =>
    guard (r = (answer true).result id)
    (← s.mark).settle mainId undefined
  | (.report unused,.fulfilled (.scalar .undef)) =>
    ({s with reports:=List.append s.reports [[]]} : Actor).settle unused undefined
  | _ => none

def step (m : Mode) (v : Bool) (s : Actor) : Option Actor := do
  let job::rest := s.tasks.queue | none
  let t := {s with
    tasks:={s.tasks with queue:=rest}
    history:=List.append s.history [job.1]}
  fire m v t job

def advance (m : Mode) (v : Bool) (xs : Option Actor) := xs.bind (step m v)

def wait (m : Mode) (v : Bool) : Nat → Option Actor → Option Actor
  | 0,s => s
  | n+1,s => wait m v n (advance m v s)

def duration (m : Mode) : Nat := if m.kind = .sync then 5 else 6

def process (m : Mode) (b v : Bool) := wait m v (duration m) (begin m b)

theorem step_defined {s t : Actor} {m v} (ok : step m v s = some t) :
    ∃ job rest, s.tasks.queue = job::rest ∧
      fire m v {s with
        tasks:={s.tasks with queue:=rest}
        history:=List.append s.history [job.1]} job = some t := by
  rw [step] at ok
  cases eq : s.tasks.queue with
  | nil => rw [eq] at ok;cases ok
  | cons => rw [eq] at ok; exact ⟨_,_,rfl,ok⟩

inductive Run (m : Mode) (v : Bool) : Actor → Nat → Actor → Prop where
  | nil : Run m v s 0 s
  | cons : step m v s = some t → Run m v t n u → Run m v s (n+1) u

theorem run_iff {s t m v n} : wait m v n (some s) = some t ↔ Run m v s n t := by
  have blocked (k : Nat) : wait m v k none = none := by
    induction k with
    | zero => rfl
    | succ _ ih => exact ih
  induction n generalizing s with
  | zero =>
    constructor
    · intro ok;cases ok;exact .nil
    · intro ok;cases ok;rfl
  | succ n ih =>
    change wait m v n (step m v s) = some t ↔ _
    constructor
    · intro ok
      cases eq : step m v s with
      | none => rw [eq,blocked] at ok;cases ok
      | some u => rw [eq] at ok;exact .cons eq (ih.mp ok)
    · intro ok
      cases ok with
      | cons eq rest => rw [eq];exact ih.mpr rest

end JsProof.Test262.GeneratorResource
