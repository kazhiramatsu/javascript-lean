import Test262ResourceInvoke
import Test262Assert

/-! Only original-intrinsic paths supported by the realm can finish.
assert.throws matches the constructor looked up on the fresh thrown
object. An unexpected exception is not an unsuccessful assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.ResourceStack
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourcePromise (World)

def success (k : Family) (m : Machine) (x : String) (op : Method) : Option (V × Machine) := do
  let (.ok v,t) ← call k m x op | none
  return (v,t)

def evaluate (k : Family) (m : Machine) : Expr → Option (V × Machine)
  | .arg a => argument k m a
  | .invoke x op => success k m x op
  | .field x => do
    let i ← ref k m x
    return (← load k m.heap i "disposed",m)
  | .extensible x => do
    guard (load k m.heap 2 "Object" = some (.object 15))
    guard (load k m.heap 15 "isExtensible" = some (.object 16))
    let i ← ref k m x
    let o ← m.heap.node i
    return (flag o.extensible,m)
  | .promiseProto x => do
    guard (load k m.heap 2 "Object" = some (.object 15))
    guard (load k m.heap 15 "getPrototypeOf" = some (.object 17))
    let (.object i,t) ← success k m x .dispose | none
    let o ← t.heap.node i
    let proto ← o.prototype
    return (.object proto,t)

def expected (k : Family) (m : Machine) : Expected → Option (V × Machine)
  | .scalar a => scalar k m a
  | .promiseProto => do
    guard (load k m.heap 2 "Promise" = some (.object 18))
    return (← load k m.heap 18 "prototype",m)

def same : V → V → Bool
  | .primitive a,.primitive b => Harness.same a b
  | .object i,.object j | .symbol i,.symbol j => decide (i = j)
  | _,_ => false

theorem same_iff (a b : V) : same a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [same,Harness.same_iff]

def exception : Resources.Failure → String × ObjectId × ObjectId
  | .typeError => ("TypeError",20,12)
  | .referenceError => ("ReferenceError",21,13)

def caught (k : Family) (m : Machine) (x : String) (op : Method)
    (err : Resources.Failure) : Option Machine := do
  let (name,ctorId,_) := exception err
  guard (load k m.heap 2 name = some (.object ctorId))
  let (_,h) := makeFunction false m.heap
  let (.error (.builtin actual),t) ← call k {m with heap := h} x op | none
  let (e,u) := ResourcePromise.makeError (exception actual).2.2 t.heap
  guard (load k u e "constructor" = some (.object ctorId))
  return {t with heap := u}

def execute (k : Family) (m : Machine) : Command → Option Machine
  | .bind name rhs => do
    let (v,t) ← evaluate k m rhs
    let u ← GlobalVar.place 2 t.heap (key name) v
    return {t with heap := u}
  | .discard x op => (success k m x op).map Prod.snd
  | .same e a => do
    let (v,t) ← evaluate k m e
    let (w,u) ← expected k t a
    guard (same v w)
    return u
  | .throws x op err => caught k m x op err
  | .distinct x y => do
    let i ← ref k m x
    let j ← ref k m y
    guard (i ≠ j)
    return m
  | .instance x => do
    guard (isInstance k m x = some true)
    return m

theorem same_step {k m e a u} :
    execute k m (.same e a) = some u ↔
      ∃ v t, evaluate k m e = some (v,t) ∧ expected k t a = some (v,u) := by
  constructor
  · intro ok
    obtain ⟨⟨v,t⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨w,j⟩,second,last⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,equal,done⟩ := Assign.bind_some_iff.mp last
    have agree := (same_iff v w).mp (gate.mp equal)
    subst w
    cases done
    exact ⟨v,t,first,second⟩
  · rintro ⟨v,t,first,second⟩
    refine Assign.bind_some_iff.mpr ⟨(v,t),first,?_⟩
    refine Assign.bind_some_iff.mpr ⟨(v,u),second,?_⟩
    exact Assign.bind_some_iff.mpr ⟨(),gate.mpr ((same_iff v v).mpr rfl),rfl⟩

theorem checked_error {k m x op err u} (ok : caught k m x op err = some u) :
    let ctorId := (exception err).2.1
    let h := (makeFunction false m.heap).2
    ∃ actual t e,
      Reads k m.heap 2 (exception err).1 (.object ctorId) ∧
      Called k {m with heap := h} x op (.error (.builtin actual),t) ∧
      ResourcePromise.makeError (exception actual).2.2 t.heap = (e,u.heap) ∧
      t.heap.node e = none ∧ u.heap.extra.errorData e = true ∧
      Reads k u.heap e "constructor" (.object ctorId) := by
  obtain ⟨_,one,last⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨answer,t⟩,got,rest⟩ := Assign.bind_some_iff.mp last
  cases answer with
  | ok => cases rest
  | error reason =>
    cases reason with
    | thrown => cases rest
    | builtin actual =>
      obtain ⟨_,two,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact ⟨actual,t,_,load_iff.mp (gate.mp one),call_iff.mp got,rfl,
        t.heap.allocate_fresh {prototype := some (exception actual).2.2},
        ite_eq_left rfl,load_iff.mp (gate.mp two)⟩

end JsProof.Test262.ResourceStack
