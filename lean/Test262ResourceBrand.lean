import Test262ResourceBrandState

/-! A failed assertion must follow the receiver check itself.
The type of an arbitrary downstream callback error is insufficient.
An async dispose method with a rejected promise has a separate path. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.ResourceBrand
open Objects ResourceStack ResourceBuiltin
open GeneratorMeta (V key ascii num flag str)

def step (k : Family) (m : Member) (s : Machine) : Op → Option Machine
  | .create name c arg => setup k s name c arg
  | .newSymbol => registerSymbol k s
  | .normal x => do
    guard (m = .field)
    let _ ← obtainTarget k m s.heap
    let (a,t) ← input k s x
    let (.normal _,_) := getter k a t.heap | none
    return t
  | .denied x => do
    let (v,t) ← prepare k m s x
    guard (Resources.read k v t.heap = none)
    let (i,h) := ResourcePromise.makeError 12 t.heap
    guard (load k h i "constructor" = some (.object 20))
    return {t with heap := h}

structure Rejected (k : Family) (m : Member) (s : Machine) (x : Receiver) (u : Machine) : Prop where
  actual : ∃ v t i,
    prepare k m s x = some (v,t) ∧ Resources.Invalid k v t.heap ∧
    ResourcePromise.makeError 12 t.heap = (i,u.heap) ∧
    t.heap.node i = none ∧ u.heap.extra.errorData i = true ∧
    Reads k u.heap i "constructor" (.object 20) ∧ t.nextSymbol = u.nextSymbol

theorem rejected {k m s x u} (ok : step k m s (.denied x) = some u) :
    Rejected k m s x u := by
  obtain ⟨⟨v,t⟩,prep,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,bad,tail⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,read,last⟩ := Assign.bind_some_iff.mp tail
  cases last
  exact ⟨v,t,_,prep,Resources.invalid_iff.mp (gate.mp bad),rfl,
    t.heap.allocate_fresh {prototype := some 12},ite_eq_left rfl,load_iff.mp (gate.mp read),rfl⟩

def run (k : Family) (m : Member) : Machine → List Op → Option Machine
  | s,[] => some s
  | s,a :: rest => (step k m s a).bind fun t => run k m t rest

inductive Trace (k : Family) (m : Member) : Machine → List Op → Machine → Prop where
  | nil : Trace k m s [] s
  | cons : step k m s a = some t → (∀ x, a = .denied x → Rejected k m s x t) →
      Trace k m t rest u → Trace k m s (a :: rest) u

theorem trace_iff {k m s ops u} : run k m s ops = some u ↔ Trace k m s ops u := by
  constructor
  · induction ops generalizing s with
    | nil => intro ok; cases ok; exact .nil
    | cons a ops ih =>
      intro ok
      obtain ⟨t,one,more⟩ := Assign.bind_some_iff.mp ok
      refine .cons one ?_ (ih more)
      rintro x rfl
      exact rejected one
  · intro trace
    induction trace with
    | nil => rfl
    | cons one _ _ ih => rw [run,one]; exact ih

def applyScript (p : Program) : Option Machine := do
  guard (¬(p.k = .async ∧ p.m = .dispose))
  let s ← beginScript p
  run p.k p.m s p.body

def check (p : Program) := (applyScript p).isSome

def Verified (strict : Bool) (p : Program) :=
  ¬(p.k = .async ∧ p.m = .dispose) ∧
  ∃ h v t s u, Introduced strict (alias p.k p.m :: p.body.filterMap Op.binding) (realm p.k) h ∧
    ResourceBuiltin.fetch p.k p.m h = some (v,t) ∧
    GlobalVar.Placed 2 (calls p.k) strict t (key (alias p.k p.m)) v s ∧
    Trace p.k p.m ⟨s,3⟩ p.body u

theorem verified {p : Program} (ok : check p = true) (strict : Bool) : Verified strict p := by
  cases done : applyScript p with
  | none => rw [check,done] at ok; cases ok
  | some u =>
    obtain ⟨_,sync,rest⟩ := Assign.bind_some_iff.mp done
    obtain ⟨s,init,more⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨h,decls,rest⟩ := Assign.bind_some_iff.mp init
    obtain ⟨⟨v,t⟩,got,last⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨w,set,made⟩ := Assign.bind_some_iff.mp last
    cases made
    exact ⟨gate.mp sync,h,v,t,w,u,declared decls strict,got,GlobalVar.placed _ set strict,trace_iff.mp more⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.ResourceBrand
