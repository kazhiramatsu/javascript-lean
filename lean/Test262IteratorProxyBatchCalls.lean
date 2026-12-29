import Test262IteratorProxyBatchRealm

/-! A read forwards the original proxy as Receiver. Unlike a wrapper
that binds returned functions, this handler returns the raw method.
Every source step calls the stored next on that very same receiver. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProxyBatch
open Objects Values Iteration
open GeneratorMeta (V key guarded)
open IteratorTrap (Graph)
open IteratorTrace (Memory Cell Response data stuck required)
open IteratorInputs (callback userNext)
open IteratorPlan (Apply Method)

def admissible (limit : Nat) (a : Apply) : Bool :=
  match a.method,a.arg with
  | .filter,.callable (.constant (.flag true)) none | .map,.callable .identity none
  | .flatMap,.callable .wrap none => true
  | .drop,.limit n => decide (n ≤ 9007199254740991)
  | .take,.limit n => decide (limit < n ∧ n ≤ 9007199254740991)
  | _,_ => false

theorem take_safe {limit k} (ok : admissible limit ⟨.take,.limit k⟩ = true) : limit < k :=
  (of_decide_eq_true (p := limit < k ∧ k ≤ 9007199254740991) ok).1

def argument (a : Apply) : V :=
  match a.arg with
  | .limit n => .primitive (.number (.ofNat n))
  | .callable _ _ => .object callback
  | .noArgs => .undef

def readOps (g : Graph) : Proxies.Hooks Cell :=
  { IteratorTrap.proxy g with read := fun h fn owner target k receiver =>
      (IteratorProxyMap.fetched g h fn owner target k receiver).getD (stuck h) }

def invoke (a : Apply) (h : Memory) : V → List V → Response
  | .primitive .undef,[v,.primitive (.number _)] =>
    match a.arg with
    | .callable code none => IteratorTrace.callback h v (.plain code)
    | _ => stuck h
  | _,_ => stuck h

def calls (g : Graph) (limit : Nat) (a : Apply) : Calls Cell := fun fn self args h =>
  if fn = userNext then
    if self = .object g.proxy ∧ args = [] then
      (IteratorProxyField.advance false g limit h).getD (stuck h)
    else stuck h
  else if fn = callback then invoke a h self args
  else IteratorInputs.hooks.call fn self args h

theorem next_valid {g n a self args h}
    (valid : (data (calls g n a userNext self args h).2).invalid = false) :
    self = .object g.proxy ∧ args = [] ∧
    IteratorProxyField.Advanced false g n h (calls g n a userNext self args h) := by
  rw [calls,ite_eq_left rfl] at valid ⊢
  split
  next eq =>
    rw [ite_eq_left eq] at valid
    cases ok : IteratorProxyField.advance false g n h with
    | some r => exact ⟨eq.1,eq.2,IteratorProxyField.advanced ok⟩
    | none => rw [ok] at valid; cases valid
  next ne => rw [ite_eq_right ne] at valid; cases valid

def hooks (g : Graph) (limit : Nat) (a : Apply) : Assignment.Closing.Hooks Cell :=
  ⟨calls g limit a,IteratorInputs.hooks.callable⟩

def context (g : Graph) (limit : Nat) (a : Apply) :=
  {IteratorInputs.context with hooks := hooks g limit a}

def begin (g : Graph) (n : Nat) (a : Apply) (h : Memory) : Option (ObjectId × Memory) := do
  guard (admissible n a)
  guard a.method.suspends
  let (.normal (.object fn),t) ← ProxyGuard.read (readOps g) (context g n a)
    g.proxy h (key a.method.label) | none
  guard (decide (fn = a.method.id))
  let ready ← ProxyGuard.enter (readOps g) (context g n a)
    .fixed (required a.method) t (argument a) g.proxy
  let (.normal (.object i),z) ← IteratorInputs.resume (hooks g n a) a.method
    (argument a) none 0 ready | none
  guard (!(data z).invalid)
  return (i,z)

def Began (g : Graph) (n : Nat) (a : Apply) (h : Memory) (i : ObjectId) (z : Memory) :=
  admissible n a = true ∧ a.method.suspends = true ∧ ∃ t ready,
    ProxyGuard.read (readOps g) (context g n a) g.proxy h (key a.method.label) =
      some (.normal (.object a.method.id),t) ∧
    ProxyGuard.Entered (readOps g) (context g n a) .fixed (required a.method) t
      (argument a) g.proxy ready ∧
    IteratorInputs.Resumed (hooks g n a) a.method (argument a) none 0 ready
      (.normal (.object i),z) ∧ (data z).invalid = false

theorem began {g n a h i z} (ok : begin g n a h = some (i,z)) :
    Began g n a h i z := by
  obtain ⟨_,shape,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,lazy,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next eq =>
    cases eq
    obtain ⟨_,fn,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,called,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,ran,rest⟩ := Assign.bind_some_iff.mp rest
    rw [of_decide_eq_true (guarded fn)] at read
    split at rest
    next eq =>
      cases eq
      obtain ⟨_,valid,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact ⟨guarded shape,guarded lazy,_,_,read,ProxyGuard.enter_iff.mp called,
        IteratorInputs.resumed ran,IteratorTrace.false_of_guard valid⟩
    · cases rest
  · cases rest

end JsProof.Test262.IteratorProxyBatch
