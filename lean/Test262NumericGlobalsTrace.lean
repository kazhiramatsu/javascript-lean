import Test262NumericGlobalsPlan

/-!
The executable checks both the real method outcomes and their receiver/argument trace. Its equivalence theorem reconstructs each successful property assignment and ToNumber transition, threading the final heap through subsequent calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericGlobals
open JsProof.Values JsProof.Objects
open JsProof.Test262.NumericGlobals
open JsProof.Objects.Conversion (valueOfKey toStringKey)

def execute (p : Predicate) (h : Store) (q : Action) : Option Store := do
  let start ← q.install h
  let (c,t) ← run ops p start [q.receiver]
  guard (c = q.expected start)
  guard (t.extra.events = q.events h start)
  guard (t.extra.called = q.counter h)
  guard (q.allocation start t)
  return t

structure Observed (p : Predicate) (h : Store) (q : Action) (start t : Store) : Prop where
  assigned : Installed q h start
  run : Invoked ops p start [q.receiver] (q.expected start,t)
  exactCalls : t.extra.events = q.events h start
  counter : t.extra.called = q.counter h
  created : q.allocation start t = true

variable {p : Predicate} {h start t : Store} {q : Action}

theorem executed_iff : execute p h q = some t ↔ ∃ start, Observed p h q start t := by
  constructor
  · intro ok
    obtain ⟨u,write,next⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨c,v⟩,call,checked⟩ := Assign.bind_some_iff.mp next
    have guardEq := fun {a : Prop} [Decidable a] {f : Unit → Option Store} =>
      show (guard a >>= f) = some t → a ∧ f () = some t from by
        by_cases yes : a
        · rw [guard,ite_eq_left yes]; exact fun done => ⟨yes,done⟩
        · rw [guard,ite_eq_right yes]; intro done; cases done
    obtain ⟨status,next⟩ := guardEq checked
    obtain ⟨events,next⟩ := guardEq next
    obtain ⟨count,next⟩ := guardEq next
    obtain ⟨allocation,next⟩ := guardEq next
    cases next
    cases status
    exact ⟨u,installed_iff.mp write,invoked_iff.mp call,events,count,allocation⟩
  · rintro ⟨u,write,run,events,count,allocation⟩
    refine Assign.bind_some_iff.mpr ⟨u,installed_iff.mpr write,?_⟩
    refine Assign.bind_some_iff.mpr ⟨_,invoked_iff.mpr run,?_⟩
    dsimp only
    rw [guard,ite_eq_left rfl,guard,ite_eq_left events,guard,ite_eq_left count,guard,ite_eq_left allocation]
    rfl

def trace (p : Predicate) : Store → List Action → Option Store
  | h,[] => some h
  | h,q::qs => (execute p h q).bind fun t => trace p t qs

inductive Steps (p : Predicate) : Store → List Action → Store → Prop where
  | done (h : Store) : Steps p h [] h
  | next {s a first r tail u} :
    Observed p s a first r → Steps p r tail u → Steps p s (a::tail) u

theorem trace_iff : trace p h qs = some t ↔ Steps p h qs t := by
  induction qs generalizing h with
  | nil =>
    constructor
    · intro result;cases result;exact .done _
    · intro done;cases done;rfl
  | cons q qs ih =>
    rw [trace,Assign.bind_some_iff]
    constructor
    · rintro ⟨u,each,rest⟩
      obtain ⟨start,ok⟩ := executed_iff.mp each
      exact .next ok (ih.mp rest)
    · intro done
      cases done with
      | next one rest => exact ⟨_,executed_iff.mpr ⟨_,one⟩,ih.mpr rest⟩

theorem Steps.deterministic (a : Steps p h qs t) (b : Steps p h qs u) : t = u :=
  Option.some.inj ((trace_iff.mpr a).symm.trans (trace_iff.mpr b))

theorem Observed.once (ok : Observed p h (.counts d b) start t) :
    t.extra.events = ⟨h.nodes.length,.object 3,hint⟩ :: start.extra.events ∧
    t.extra.called = .ofNat 1 ∧
    ∃ n, Numeric ops start [.object 3] (.normal n,t) ∧ p.inspect n = b :=
  ⟨ok.exactCalls,ok.counter,boolean.mp (invoked_iff.mpr ok.run)⟩

theorem Observed.invalid (ok : Observed p h (.rejects v) start t) :
    Numeric ops start [.object 3] (.typeError,t) ∧ t.extra.events = h.extra.events :=
  ⟨denied.mp (invoked_iff.mpr ok.run),ok.exactCalls⟩

theorem Observed.abrupt (ok : Observed p h q start t)
    (user : q.expected start = .throwValue e) :
    Numeric ops start [q.receiver] (.throwValue e,t) := by
  have hit := invoked_iff.mpr ok.run
  rw [user] at hit
  exact raised.mp hit

def Runs (p : Program) := p.actions ≠ [] ∧
  ∃ t, Steps p.kind p.start.heap p.actions t

def approved (p : Program) :=
  decide (p.actions ≠ []) && (trace p.kind p.start.heap p.actions).isSome

theorem approved_iff : approved pgr = true ↔ Runs pgr := by
  rw [approved,Runs,Bool.and_eq_true,decide_eq_true_eq]
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · cases hit : trace pgr.kind pgr.start.heap pgr.actions with
    | none => intro yes; cases yes
    | some v => exact fun _ => ⟨v,trace_iff.mp hit⟩
  · rintro ⟨v,yes⟩;rw [trace_iff.mpr yes];rfl

end JsProof.Test262.NumericGlobals
