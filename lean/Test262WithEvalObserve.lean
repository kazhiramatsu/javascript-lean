import Test262WithEvalEffects

/-!
Observe the heap after leaving the object environment. Reading the deleted slot produces undefined. Further member access, indexing or invocation of that value throws TypeError. Checks evaluate in order and fail closed on unsupported operations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WithEval
open Objects
open GeneratorMeta (key flag num strict unpack repack)

inductive Access where
  | field (name : String)
  | element
  | invoke
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Probe where
  | binding | deleted | direct | nested (which : Access)
  deriving Repr, DecidableEq, Lean.ToExpr

def codeAt (id : Nat) : Code → Option Nat
  | [] => none
  | (i,n)::rest => if id = i then some n else codeAt id rest

def get (h : Store) (id : Nat) (k : Key) :=
  Objects.get (scope "p1").calls h id k (.object id) h.nodes.length

def call (id : Nat) (h : Store) : Option (Outcome Code Objects.Value) := do
  let n ← codeAt id h.extra
  let (.ok v,t) ← ReturnFlow.invoke .undef (ReturnFlow.leave (num n)) h | none
  pure (.normal v,t)

theorem called {id h n} (found : codeAt id h.extra = some n) :
    call id h = some (.normal (num n),h) := repack found rfl

def inspect (a : Access) (v : Objects.Value) (h : Store) :
    Option (Outcome Code Objects.Value) :=
  match v with
  | .primitive .undef | .primitive .null => some (.typeError,h)
  | .object id =>
    match a with
    | .field name => get h id (key name)
    | .element => get h id (Objects.Assign.indexKey 2)
    | .invoke => call id h
  | _ => none

def evaluate : Probe → Store → Option (Outcome Code Objects.Value)
  | .binding,h => do
    let (v,t) ← fetch (scope "x") [globalScope] globalScope h
    pure (.normal v,t)
  | .deleted,h => do get (← enter h) 1 (key "del")
  | .direct,h => do get (← enter h) 1 (key "p1")
  | .nested a,h => do
    let (.normal v,t) ← get (← enter h) 1 (key "p1") | none
    inspect a v t

theorem missing_errors (outside old caught a) :
    ∃ t, execute .remove (initial outside old true caught) = some (flag true,t) ∧
      evaluate .direct t = some (.normal .undef,t) ∧
      evaluate .deleted t = some (.normal (flag true),t) ∧
      evaluate (.nested a) t = some (.typeError,t) :=
  ⟨_,remove_effects ..,rfl,rfl,rfl⟩

structure Check where
  path : Probe
  same : Bool
  expected : Atom
  deriving Repr, DecidableEq, Lean.ToExpr

def checkOne (q : Check) (s : Store) : Option Store := do
  let (.normal value,t) ← evaluate q.path s | none
  guard (strict value q.expected.value = q.same)
  pure t

def Holds (q : Check) (s t : Store) :=
  ∃ v, evaluate q.path s = some (.normal v,t) ∧ strict v q.expected.value = q.same

theorem checkOne_iff {q s t} : checkOne q s = some t ↔ Holds q s t := by
  constructor
  · intro ok
    obtain ⟨⟨result,u⟩,got,ok⟩ := unpack ok
    cases result with
    | normal v =>
      obtain ⟨_,same,ok⟩ := unpack ok
      cases ok
      exact ⟨v,got,ScopeEval.allowed same⟩
    | _ => cases ok
  · rintro ⟨v,got,eq⟩
    exact repack got (repack (x := ()) (by simp [guard,eq]) rfl)

def checks : List Check → Store → Option Store
  | [],s => some s
  | q::qs,s => do checks qs (← checkOne q s)

inductive Checked : List Check → Store → Store → Prop where
  | stop : Checked [] s s
  | more : Holds q s t → Checked qs t u → Checked (q::qs) s u

theorem checks_iff {qs s t} : checks qs s = some t ↔ Checked qs s t := by
  induction qs generalizing s with
  | nil =>
    constructor
    · intro h;cases h;exact .stop
    · intro h;cases h;rfl
  | cons q qs ih =>
    constructor
    · intro h
      obtain ⟨_,ok,h⟩ := unpack h
      exact .more (checkOne_iff.mp ok) (ih.mp h)
    · intro h
      cases h with
      | more ok rest => exact repack (checkOne_iff.mpr ok) (ih.mpr rest)

end JsProof.Test262.WithEval
