import ObjectTypedInput

/-!
Determinacy and adequacy of the bounded constructor evaluator for its
unbounded step relation. Getter and iterator failure preserve their
last heap and cannot trigger any target writes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.ObjectInput
open Values

open Static (Frame End Route Phase)
open Assignment.Closing (Hooks)
open ConstructorRealm (Created)
variable {S : Type}

def run (ops : Ops S) (e : Element) (i : ObjectId) : Nat → Heap S → Frame → Option (End S)
  | 0,_,_ => none
  | n+1,h,p =>
    match Static.stopped p with
    | some (phase,status) => some ⟨phase,status,h⟩
    | none => do
      let (q,t) ← tick ops e i h p
      run ops e i n t q

inductive Runs (ops : Ops S) (e : Element) (i : ObjectId) : Heap S → Frame → End S → Prop where
  | stop : Runs ops e i h (.stop site exit) ⟨site,exit,h⟩
  | next : Step ops e i h p t q → Runs ops e i t q out → Runs ops e i h p out

variable {ops : Ops S} {e : Element} {i : ObjectId} {h t : Heap S} {r : Route}
  {p q : Frame} {out : End S} {n : Nat}

theorem sound (ok : run ops e i n h p = some out) : Runs ops e i h p out := by
  induction n generalizing h p with
  | zero => cases ok
  | succ _ ih =>
    rw [run] at ok
    cases done : Static.stopped p with
    | some status => cases p <;> cases done;cases ok;exact .stop
    | none =>
      rw [done] at ok
      obtain ⟨⟨_,_⟩,one,rest⟩ := Assign.bind_some_iff.mp ok
      exact .next (tick_iff.mp one) (ih rest)

theorem Runs.complete (steps : Runs ops e i h p out) :
    ∃ min, ∀ n, min ≤ n → run ops e i n h p = some out := by
  induction steps with
  | stop =>
    refine ⟨1,?_⟩
    intro n bound
    cases n with
    | zero => cases bound
    | succ => rfl
  | @next h p t q out one _ ih =>
    obtain ⟨min,done⟩ := ih
    refine ⟨min+1,?_⟩
    intro n bound
    cases n with
    | zero => cases bound
    | succ n =>
      have live : Static.stopped p = none := by cases p <;> first | rfl | cases one
      rw [run,live]
      exact Assign.bind_some_iff.mpr ⟨_,tick_iff.mpr one,done n (Nat.le_of_succ_le_succ bound)⟩

theorem Runs.unique {other : End S} (a : Runs ops e i h p out)
    (b : Runs ops e i h p other) : out = other := by
  obtain ⟨n,left⟩ := a.complete
  obtain ⟨m,right⟩ := b.complete
  exact Option.some.inj ((left (n+m) (Nat.le_add_right _ _)).symm.trans
    (right (n+m) (Nat.le_add_left _ _)))

structure Request where
  ctor : ObjectId
  arg : ObjectId
  iterator : SymbolId

def evaluate (ops : Ops S) (e : Element) (a : Request) (n : Nat) (h : Heap S) :
    Option (End S) := do
  let (.normal id,t) ← ConstructorRealm.create (prototype ops h) a.ctor h | none
  run ops e id n t (.source a.arg a.iterator)

def Constructs (ops : Ops S) (e : Element) (a : Request) (h : Heap S) (out : End S) :=
  ∃ id t, Created (prototype ops h) a.ctor h (.normal id,t) ∧
    Runs ops e id t (.source a.arg a.iterator) out

variable {a : Request}

theorem evaluated (ok : evaluate ops e a n h = some out) : Constructs ops e a h out := by
  obtain ⟨⟨ret,t⟩,fresh,run⟩ := Assign.bind_some_iff.mp ok
  cases ret with
  | normal id => exact ⟨id,t,ConstructorRealm.create_iff.mp fresh,sound run⟩
  | _ => cases run

theorem Constructs.complete (steps : Constructs ops e a h out) :
    ∃ min, ∀ n, min ≤ n → evaluate ops e a n h = some out := by
  obtain ⟨id,t,created,run⟩ := steps
  obtain ⟨min,ok⟩ := run.complete
  refine ⟨min,fun n le => ?_⟩
  rw [evaluate,ConstructorRealm.create_iff.mpr created]
  exact ok n le

theorem Constructs.unique {other : End S} (x : Constructs ops e a h out)
    (y : Constructs ops e a h other) : out = other := by
  obtain ⟨n,left⟩ := x.complete
  obtain ⟨m,right⟩ := y.complete
  exact Option.some.inj ((left (n+m) (Nat.le_add_right _ _)).symm.trans
    (right (n+m) (Nat.le_add_left _ _)))

theorem method_throw {obj : ObjectId} {sym : SymbolId} {err : Value}
    (exception : Get ops.hooks.call h obj (.symbol sym) (.object obj) h.nodes.length (.throwValue err,t)) :
    Runs ops e i h (.source obj sym) ⟨.lookup,.throwValue err,t⟩ :=
  .next (q:=.stop .lookup (.throwValue err)) ⟨_,exception,rfl⟩ .stop

theorem noncallable {obj : ObjectId} {fn : ObjectId}
    (bad : ops.hooks.callable h fn = false) :
    Runs ops e i h (.method obj (.object fn)) ⟨.lookup,.typeError,h⟩ := by
  refine .next (q:=.stop .lookup .typeError) ?_ .stop
  change Static.Performed _ _ _ _ (if ops.hooks.callable h fn then _ else _)
  rw [bad,ite_eq_right (by decide)]
  exact ⟨rfl,rfl⟩

theorem advance_throw {iter : Iteration.Record} {xs : List Value} {reason}
    (step : Iteration.Moved ops.hooks true iter h (.failed .advance reason,t)) :
    Runs ops e i h (.collect iter xs) ⟨.pull .advance,reason.completion,t⟩ :=
  .next (q:=.stop (.pull .advance) reason.completion) ⟨_,step,rfl⟩ .stop

/-- If internal allocation is unavailable, a completed proof has not
reached the allocation step. The same prefix and completion work for
every element type, including the otherwise incompatible BigInt cases. -/
theorem Runs.before_allocation
    (disabled : ∀ s w, ops.attach s w = none) (steps : Runs ops e i h p out) (other : Element) :
    Runs ops other i h p out := by
  induction steps with
  | stop => exact .stop
  | @next h p t q out one _ ih =>
    refine .next ?_ ih
    cases p with
    | build r =>
      obtain ⟨_,_,_,_,_,bad,_⟩ := one
      rw [disabled] at bad
      cases bad
    | _ => exact one

theorem Constructs.before_allocation
    (disabled : ∀ s w, ops.attach s w = none) (steps : Constructs ops e a h out)
    (other : Element) : Constructs ops other a h out := by
  obtain ⟨id,t,made,started⟩ := steps
  exact ⟨id,t,made,started.before_allocation disabled _⟩

end JsProof.Objects.TypedArrays.ObjectInput
