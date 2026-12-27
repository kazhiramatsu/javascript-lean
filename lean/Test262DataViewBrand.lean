import Test262DataViewRead

/-! Brand failures before either conversion. The assertion trace keeps
the evaluated receivers and the proof records the state in which each
was rejected. The pinned assert.throws callback then returns control
to the next statement. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewBrand
open Objects DataViews TypedArrayBrands

def Target.Registered : Target → Prop
  | .method op => DataViewTable.signature op ∈ Properties.standard "DataView"
  | .getter g => DataViewTable.accessor (.named (DataViewTable.accessorKey g)) = some g

theorem Target.registered (target : Target) : target.Registered := by
  cases target with
  | method op => exact DataViewTable.listed op
  | getter g => exact (DataViewTable.accessor_exact g).1

-- A descriptor object is fresh. Its .get reference is extracted
-- immediately and the descriptor itself cannot be named later.
def Target.initial : Target → Store
  | .method _ => {}
  | .getter _ => ({} : Store).push .plain

def Target.Rejected (h : Store) (receiver : V) : Target → Prop
  | .method op =>
    ∀ (S : Type) (input : Conversions S) (state : S),
      Prepares (DataViewTable.slots h) receiver op input state (.error .brand,state)
  | .getter g =>
    ∀ load, get (DataViewTable.slots h) load receiver g = .error .brand

theorem Target.rejects (target : Target) {h : Store} {receiver : V}
    (absent : read (DataViewTable.slots h) receiver = none) : target.Rejected h receiver := by
  cases target with
  | method op =>
    exact fun _ input state => prepares_iff.mp (missing_first absent op input state)
  | getter g => exact fun load => getter_missing absent load g

def step (h : Store) : Statement → Option (Option V × Store)
  | .bind name init => do
    guard (h.lookup name = none)
    let (value,t) ← init.eval h
    return (none,t.declare name value)
  | .test expected arg => do
    let (value,t) ← arg.eval h
    guard (read (DataViewTable.slots t) value = none ∧ Failure.brand.error = expected)
    return (some value,t)

def record : Option V → List V → List V
  | none,trace => trace
  | some value,trace => value :: trace

def run (h : Store) : List Statement → Option (List V × Store)
  | [] => some ([],h)
  | s :: rest => do
    let (out,t) ← step h s
    let (trace,u) ← run t rest
    return (record out trace,u)

def tested : Statement → Bool
  | .test .. => true
  | _ => false

def check (p : Program) : Bool := p.statements.any tested && (run p.target.initial p.statements).isSome

inductive Step (target : Target) : Store → Statement → Option V → Store → Prop where
  | bind : h.lookup name = none → init.eval h = some (value,t) →
      Step target h (.bind name init) none (t.declare name value)
  | test : arg.eval h = some (value,t) → read (DataViewTable.slots t) value = none →
      Failure.brand.error = expected → target.Rejected t value →
      Step target h (.test expected arg) (some value) t

inductive Runs (target : Target) : Store → List Statement → List V → Store → Prop where
  | nil : Runs target h [] [] h
  | cons : Step target h s event t → Runs target t rest events u →
      Runs target h (s :: rest) (record event events) u

variable {target : Target} {h t u : Store} {s : Statement}
  {event : Option V} {ss : List Statement} {trace : List V}

theorem step_iff : step h s = some (event,t) ↔ Step target h s event t := by
  constructor
  · intro ok
    cases s with
    | bind name init =>
      rw [step] at ok
      by_cases fresh : h.lookup name = none
      · rw [guard,ite_eq_left fresh] at ok
        dsimp only [Bind.bind,Option.bind] at ok
        cases eval : init.eval h with
        | none => rw [eval] at ok;cases ok
        | some v =>
          obtain ⟨x,current⟩ := v
          rw [eval] at ok
          cases ok;exact .bind fresh eval
      · rw [guard,ite_eq_right fresh] at ok;cases ok
    | test expected arg =>
      rw [step] at ok
      obtain ⟨⟨x,current⟩,eval,rest⟩ := Assign.bind_some_iff.mp ok
      dsimp only [guard] at rest
      by_cases valid : read (DataViewTable.slots current) x = none ∧ Failure.brand.error = expected
      · rw [ite_eq_left valid] at rest
        cases rest
        exact .test eval valid.1 valid.2 (target.rejects valid.1)
      · rw [ite_eq_right valid] at rest;cases rest
  · intro done
    cases done with
    | bind fresh eval =>
      rw [step,guard,ite_eq_left fresh]
      dsimp only [Bind.bind,Option.bind]
      rw [eval];rfl
    | test eval miss same _ =>
      rw [step,eval]
      dsimp only [Bind.bind,Option.bind]
      rw [guard,ite_eq_left (And.intro miss same)];rfl

theorem run_iff : run h ss = some (trace,t) ↔ Runs target h ss trace t := by
  constructor
  · induction ss generalizing h trace with
    | nil => intro eq;cases eq;exact .nil
    | cons s ss ih =>
      intro eq
      rw [run] at eq
      obtain ⟨⟨observed,r⟩,first,rest⟩ := Assign.bind_some_iff.mp eq
      obtain ⟨⟨events,last⟩,suffix,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact .cons (step_iff.mp first) (ih suffix)
  · intro ok
    induction ok with
    | nil => rfl
    | cons first _ ih =>
      rw [run,step_iff.mpr first]
      dsimp only [Bind.bind,Option.bind]
      rw [ih];rfl

theorem Runs.unique {other : List V} (one : Runs target h ss trace t)
    (two : Runs target h ss other u) : trace = other ∧ t = u := by
  cases Option.some.inj ((run_iff.mpr one).symm.trans (run_iff.mpr two))
  exact ⟨rfl,rfl⟩

theorem Runs.count (ok : Runs target h ss trace t) :
    trace.length = (ss.filter tested).length := by
  induction ok with
  | nil => rfl
  | cons first _ ih =>
    cases first with
    | bind => exact ih
    | test => exact congrArg Nat.succ ih

theorem Runs.rejected (ok : Runs target h ss trace t) {x : V} (seen : x ∈ trace) :
    ∃ r, read (DataViewTable.slots r) x = none ∧ target.Rejected r x := by
  induction ok with
  | nil => cases seen
  | cons first _ ih =>
    cases first with
    | bind => exact ih seen
    | test _ absent _ rejected =>
      cases seen with
      | head => exact ⟨_,absent,rejected⟩
      | tail _ later => exact ih later

structure Verified (p : Program) (events : List V) (last : Store) : Prop where
  binding : p.target.Registered
  nonempty : p.statements.any tested = true
  execution : Runs p.target p.target.initial p.statements events last

theorem verified_iff {p : Program} : check p = true ↔ ∃ events last, Verified p events last := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨has,yes⟩
    cases result : run p.target.initial p.statements with
    | none => rw [result] at yes;cases yes
    | some pair =>
      obtain ⟨seen,last⟩ := pair
      exact ⟨_,_,p.target.registered,has,run_iff.mp result⟩
  · rintro ⟨_,_,ok⟩
    exact ⟨ok.nonempty,by rw [run_iff.mpr ok.execution];rfl⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p events last, Arrow.Lexed strict effective ts ∧ parse ts = some p ∧ Verified p events last

theorem pass {src header body : String} {ts : Arrow.Tokens} {program : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : Arrow.lexAll body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨_,_,done⟩ := verified_iff.mp ok
  exact ⟨_,_,_,_,Arrow.lexed bind comment tokens strict,parsed,done⟩

end JsProof.Test262.DataViewBrand
