import ObjectModel

/-! Internal-method requests for Object.assign. The operations are supplied
by the calling realm. An unsupported request produces none. Abrupt
ECMAScript completions always retain the resulting heap and observation.
Each successful request exposes its result to its continuation. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Assign

variable {S A B C : Type}

structure Ops (S : Type) where
  box : Heap S → Value → Option (Outcome S ObjectId)
  keys : Heap S → ObjectId → Option (Outcome S (List Key))
  own : Heap S → ObjectId → Key → Option (Outcome S (Option Descriptor))
  read : Heap S → ObjectId → Key → Option (Outcome S Value)
  write : Heap S → ObjectId → Key → Value → Option (Outcome S Bool)

inductive Request : Type → Type where
  | box (input : Value) : Request ObjectId
  | keys (source : ObjectId) : Request (List Key)
  | own (source : ObjectId) (key : Key) : Request (Option Descriptor)
  | read (source : ObjectId) (key : Key) : Request Value
  | write (target : ObjectId) (key : Key) (value : Value) : Request Bool

inductive Event where
  | box (input : Value) (result : Completion ObjectId)
  | keys (source : ObjectId) (result : Completion (List Key))
  | own (source : ObjectId) (key : Key) (result : Completion (Option Descriptor))
  | read (source : ObjectId) (key : Key) (result : Completion Value)
  | write (target : ObjectId) (key : Key) (value : Value) (result : Completion Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

def Request.invoke (ops : Ops S) (h : Heap S) : Request A → Option (Outcome S A)
  | .box v => ops.box h v
  | .keys i => ops.keys h i
  | .own i k => ops.own h i k
  | .read i k => ops.read h i k
  | .write i k v => ops.write h i k v

def Request.record : Request A → Completion A → Event
  | .box v, r => .box v r
  | .keys i, r => .keys i r
  | .own i k, r => .own i k r
  | .read i k, r => .read i k r
  | .write i k v, r => .write i k v r

structure Trace (S A : Type) where
  result : Completion A
  heap : Heap S
  events : List Event
  deriving Repr, DecidableEq, Lean.ToExpr

def Trace.prepend (events : List Event) (t : Trace S A) : Trace S A :=
  { t with events := events ++ t.events }

inductive Plan (A : Type) : Type 1 where
  | done (value : A)
  | typeError
  | step {B : Type} (req : Request B) (more : B → Plan A)

def Plan.bind : Plan A → (A → Plan B) → Plan B
  | .done a, next => next a
  | .typeError, _ => .typeError
  | .step r k, next => .step r (fun x => (k x).bind next)

instance : Pure Plan := ⟨Plan.done⟩
instance : Bind Plan := ⟨Plan.bind⟩

def ask (r : Request A) : Plan A := .step r .done

def Plan.run (ops : Ops S) (h : Heap S) : Plan A → Option (Trace S A)
  | .done a => some ⟨.normal a,h,[]⟩
  | .typeError => some ⟨.typeError,h,[]⟩
  | .step r k =>
    match r.invoke ops h with
    | none => none
    | some (.typeError,h') => some ⟨.typeError,h',[r.record .typeError]⟩
    | some (.throwValue e,h') => some ⟨.throwValue e,h',[r.record (.throwValue e)]⟩
    | some (.normal x,h') =>
      ((k x).run ops h').map (Trace.prepend [r.record (.normal x)])

-- The inductive execution records exactly the requests that ran. There
-- is no continuation premise for an abrupt request.
inductive Executes (ops : Ops S) : Heap S → Plan A → Trace S A → Prop where
  | done : Executes ops h (.done x) ⟨.normal x,h,[]⟩
  | typeError : Executes ops h .typeError ⟨.typeError,h,[]⟩
  | failed {B : Type} {r : Request B} {k : B → Plan A} : r.invoke ops h = some (.typeError,h') →
    Executes ops h (.step r k) ⟨.typeError,h',[r.record .typeError]⟩
  | thrown {B : Type} {r : Request B} {k : B → Plan A} : r.invoke ops h = some (.throwValue e,h') →
    Executes ops h (.step r k) ⟨.throwValue e,h',[r.record (.throwValue e)]⟩
  | next {B : Type} {x : B} {r : Request B} {k : B → Plan A} : r.invoke ops h = some (.normal x,h') →
    Executes ops h' (k x) t →
    Executes ops h (.step r k) (t.prepend [r.record (.normal x)])

variable {ops : Ops S} {h : Heap S} {p : Plan A} {t u : Trace S A}

theorem Executes.run (steps : Executes ops h p t) : p.run ops h = some t := by
  induction steps with
  | done | typeError => rfl
  | failed hit | thrown hit => rw [Plan.run,hit]
  | next hit _ ih => simp only [Plan.run,hit,ih,Option.map_some]

theorem map_some {f : A → B} {x : Option A} {v : B} (ok : x.map f = some v) :
    ∃ a, x = some a ∧ f a = v := by
  cases x with
  | none => cases ok
  | some a => exact ⟨a,rfl,Option.some.inj ok⟩

theorem bind_some_iff {f : A → Option B} {x : Option A} {v : B} :
    x.bind f = some v ↔ ∃ a, x = some a ∧ f a = some v := by
  cases x with
  | none =>
    refine ⟨fun bad => (by cases bad),?_⟩
    rintro ⟨_,bad,_⟩
    cases bad
  | some a =>
    refine ⟨fun ok => ⟨a,rfl,ok⟩,?_⟩
    rintro ⟨_,eq,ok⟩
    cases eq
    exact ok

theorem run_iff : p.run ops h = some t ↔ Executes ops h p t := by
  refine ⟨?_,Executes.run⟩
  induction p generalizing h t with
  | done => intro ok; cases ok; exact .done
  | typeError => intro ok; cases ok; exact .typeError
  | step r k ih =>
    rw [Plan.run]
    cases hit : r.invoke ops h with
    | none => intro ok; cases ok
    | some out =>
      obtain ⟨result,h'⟩ := out
      cases result with
      | typeError => intro ok; cases ok; exact .failed hit
      | throwValue e => intro ok; cases ok; exact .thrown hit
      | normal x =>
        intro ok
        obtain ⟨rest,ran,rfl⟩ := map_some ok
        exact .next hit (ih x ran)

theorem Executes.deterministic (a : Executes ops h p t) (b : Executes ops h p u) : t = u :=
  Option.some.inj (a.run.symm.trans b.run)

end JsProof.Objects.Assign
