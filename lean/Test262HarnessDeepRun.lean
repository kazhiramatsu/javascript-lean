import Test262HarnessDeepFormat

/-!
An expected failure must be a real mismatch. Construct the resulting Test262Error and run the existing catch handler to compare the constructor by identity. Neither a missing comparison nor an unmodelled abrupt completion is success.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessDeep
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def check (strict : Bool) (s : Store) (expectFailure : Bool) (x y : Expr) : Option Store := do
  let expected ← fetch strict "Test262Error" s.heap
  let w := if expectFailure then {s with heap := (s.heap.allocate HarnessSelf.functionObject).2} else s
  let (a,t) ← eval strict 16 w x
  let (b,u) ← eval strict 16 t y
  let (answer,_) ← compare u 24 [] (.values a b)
  if expectFailure then
    guard (answer = false)
    let msg ← failure u a b
    let handler := TryCatch.catchAs "thrown" (HarnessSelf.catches strict expected [])
    let (.returned .undef,h) ← TryFlow.run .undef (HarnessSelf.failWith msg)
      (some handler) none u.heap | none
    pure {u with heap := h}
  else
    guard (answer = true)
    pure u

inductive Observed (strict : Bool) (s : Store) (x y : Expr) : Bool → Store → Prop where
  | equal (left : eval strict 16 s x = some (a,t))
      (right : eval strict 16 t y = some (b,u))
      (result : Compared u 24 [] (.values a b) (true,c)) : Observed strict s x y false u
  | caught (name : fetch strict "Test262Error" s.heap = some expected)
      (left : eval strict 16 {s with heap := (s.heap.allocate HarnessSelf.functionObject).2} x = some (a,t))
      (right : eval strict 16 t y = some (b,u))
      (result : Compared u 24 [] (.values a b) (false,c))
      (message : failure u a b = some msg)
      (run : TryFlow.Execution .undef (HarnessSelf.failWith msg)
        (some (TryCatch.catchAs "thrown" (HarnessSelf.catches strict expected []))) none
        u.heap (.returned .undef,h)) : Observed strict s x y true {u with heap := h}

theorem observed {strict s bad x y t} (ok : check strict s bad x y = some t) :
    Observed strict s x y bad t := by
  obtain ⟨ctor,name,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨a,u⟩,left,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨b,v⟩,right,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨answer,cache⟩,comparison,rest⟩ := Assign.bind_some_iff.mp rest
  cases bad with
  | false =>
    obtain ⟨_,valid,last⟩ := Assign.bind_some_iff.mp rest
    have eq := gate.mp valid
    subst answer
    cases last
    exact .equal left right (compared_iff.mp comparison)
  | true =>
    obtain ⟨_,invalid,rest⟩ := Assign.bind_some_iff.mp rest
    have eq := gate.mp invalid
    subst answer
    obtain ⟨msg,formatted,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨r,h⟩,run,last⟩ := Assign.bind_some_iff.mp rest
    cases r <;> try cases last; done
    rename_i value
    cases value <;> try cases last; done
    rename_i data
    cases data <;> cases last
    exact .caught name left right (compared_iff.mp comparison) formatted (TryFlow.run_iff.mp run)

def step (strict : Bool) (s : Store) : Statement → Option Store
  | .bind name value => do
    let (v,t) ← eval strict 16 s value
    let h ← HarnessSelf.declare strict name v t.heap
    pure {t with heap := h}
  | .link name field source => link strict name field source s
  | .probe bad x y => check strict s bad x y

def runAll (strict : Bool) : Store → Program → Option Store
  | s,[] => some s
  | s,x::xs => do runAll strict (← step strict s x) xs

inductive Trace (strict : Bool) : Store → Program → Store → Prop where
  | nil : Trace strict s [] s
  | bind (made : eval strict 16 s expr = some (v,u))
      (name : HarnessSelf.declare strict k v u.heap = some h)
      (next : Trace strict {u with heap := h} xs t) :
      Trace strict s (.bind k expr::xs) t
  | linkStep (put : link strict name memberKey source s = some u)
      (next : Trace strict u xs t) : Trace strict s (.link name memberKey source::xs) t
  | checked (yes : Observed strict s x y bad u)
      (next : Trace strict u xs t) : Trace strict s (.probe bad x y::xs) t

theorem traced {strict s p t} (ok : runAll strict s p = some t) : Trace strict s p t := by
  induction p generalizing s with
  | nil => cases ok;exact .nil
  | cons x xs ih =>
    obtain ⟨u,act,rest⟩ := Assign.bind_some_iff.mp ok
    cases x with
    | bind k e =>
      obtain ⟨⟨v,w⟩,made,more⟩ := Assign.bind_some_iff.mp act
      obtain ⟨h,name,last⟩ := Assign.bind_some_iff.mp more
      cases last
      exact .bind made name (ih rest)
    | link => exact .linkStep act (ih rest)
    | probe => exact .checked (observed act) (ih rest)

def tests : Program → Bool
  | [] => false
  | .probe _ _ _::_ => true
  | _::xs => tests xs

def run (strict : Bool) (p : Program) := do
  guard (tests p)
  runAll strict initial p

def Execution (strict : Bool) (h : Store) (p : Program) := tests p = true ∧ Trace strict initial p h

theorem executed {strict p t} (ok : run strict p = some t) : Execution strict t p := by
  obtain ⟨_,present,rest⟩ := Assign.bind_some_iff.mp ok
  exact ⟨gate.mp present,traced rest⟩

def Runs (p : Program) := ∀ strict, ∃ t, run strict p = some t ∧ Execution strict t p
def approved (p : Program) := (run false p).isSome && (run true p).isSome

theorem complete {p strict} : (run strict p).isSome = true ↔
    ∃ t, run strict p = some t ∧ Execution strict t p := by
  constructor
  · intro ok
    cases eq : run strict p with
    | none => rw [eq] at ok;cases ok
    | some t => exact ⟨t,rfl,executed eq⟩
  · rintro ⟨t,eq,_⟩;rw [eq];rfl

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true]
  exact ⟨fun ⟨f,t⟩ s => by cases s;exact complete.mp f;exact complete.mp t,
    fun ok => ⟨complete.mpr (ok false),complete.mpr (ok true)⟩⟩

end JsProof.Test262.HarnessDeep
