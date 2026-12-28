import Test262WithEvalObserve

/-!
Only the TypeError path of the nested guard is admitted. It occurs before evaluating the comparison's right operand or the Test262 failure branch. Store the catch assignment in the already declared global x, then evaluate every remaining comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WithEval
open Objects
open GeneratorMeta (key flag num strict unpack repack)

structure Recovery where
  which : Access
  expected : Atom
  assigned : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

def typeErrorValue : Objects.Value := .object 13

def attempt (r : Recovery) : TryFlow.Action Store Objects.Value := fun h => do
  let (.typeError,t) ← evaluate (.nested r.which) h | none
  pure (.thrown typeErrorValue,t)

def capture (n : Nat) : TryFlow.Handler Store Objects.Value := fun _ h => do
  let (_,t) ← assign (scope "x") [globalScope] globalScope (fun s => some (num n,s)) h
  pure (.normal none,t)

def recover : Option Recovery → Store → Option Store
  | none,h => some h
  | some r,h => do
    let (.normal _,t) ← TryFlow.run .undef (attempt r) (some (capture r.assigned)) none h | none
    pure t

inductive Recovered : Option Recovery → Store → Store → Prop where
  | absent : Recovered none h h
  | captured :
      evaluate (.nested r.which) h = some (.typeError,t) →
      Assigned (scope "x") [globalScope] globalScope (fun s => some (num r.assigned,s))
        t (num r.assigned) u →
      Recovered (some r) h u

theorem recover_iff {r h u} : recover r h = some u ↔ Recovered r h u := by
  cases r with
  | none =>
    constructor
    · intro h; cases h; exact .absent
    · intro h; cases h; rfl
  | some r =>
    constructor
    · intro ok
      obtain ⟨⟨completed,t⟩,ran,ok⟩ := unpack ok
      obtain ⟨⟨body,z⟩,tried,ran⟩ := unpack ran
      obtain ⟨⟨e,s⟩,threw,tried⟩ := unpack tried
      cases e with
      | typeError =>
        cases tried
        obtain ⟨⟨done,w⟩,handled,ran⟩ := unpack ran
        change capture r.assigned typeErrorValue z = _ at handled
        obtain ⟨⟨v,y⟩,wrote,handled⟩ := unpack handled
        cases handled
        cases ran
        cases ok
        obtain ⟨p,q,resolved,rhs,assigned⟩ := assign_iff.mp wrote
        cases rhs
        exact .captured threw ⟨_,_,resolved,rfl,assigned⟩
      | _ => cases tried
    · intro ok
      cases ok with
      | captured threw assigned =>
        have invoke := assign_iff.mpr assigned
        have body := TryFlow.caught (u := Objects.Value.undef) (body := attempt r)
          (k := capture r.assigned) (e := .normal none)
          (repack threw rfl) (repack invoke rfl)
        exact repack (TryFlow.run_iff.mpr body) rfl

structure Program where
  outer : Atom
  old : Item
  update : Update
  handler : Option Recovery
  tests : List Check
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.start (p : Program) := initial p.outer p.old p.update.deleting p.handler.isSome

def run (p : Program) : Option Store := do
  let (_,t) ← execute p.update p.start
  let u ← recover p.handler t
  checks p.tests u

def Observed (p : Program) :=
  ∃ v t u w, Executed p.update p.start v t ∧
    fetch (scope "p1") [globalScope] globalScope t = some (p.outer.value,t) ∧
    Recovered p.handler t u ∧ Checked p.tests u w

def check (p : Program) : Bool := (run p).isSome

theorem check_iff {p} : check p = true ↔ Observed p := by
  constructor
  · intro ok
    cases result : run p with
    | none => rw [check,result] at ok;cases ok
    | some w =>
      obtain ⟨⟨v,t⟩,exec,result⟩ := unpack result
      obtain ⟨u,caught,verified⟩ := unpack result
      exact ⟨v,t,u,w,execute_iff.mp exec,(outside_preserved exec).2,
        recover_iff.mp caught,checks_iff.mp verified⟩
  · rintro ⟨_,_,_,w,exec,_,caught,verified⟩
    have eq : run p = some w := repack (execute_iff.mpr exec)
      (repack (recover_iff.mpr caught) (checks_iff.mpr verified))
    rw [check,eq]
    rfl

end JsProof.Test262.WithEval
