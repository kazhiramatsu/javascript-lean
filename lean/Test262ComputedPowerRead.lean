import Test262ComputedPowerDecl
import Test262ComputedPowerAction

/-!
Every reference must use the declaration expression, directly or through String. Exhaustion, trailing input and an empty assertion list cannot yield positive results.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedPower
open Values (Number Datum Text)
open Objects (Key Object Descriptor Found Heap Outcome)
open Classes.DecimalKeys (Fixed splitBind)
open Classes.DecimalKeys (Tag)

namespace Read

def reference (e : Expr) (ts : Tokens) : Option (Bool × Tokens) := do
  match ts with
  | .plain ⟨.word "String",_⟩::t =>
    let t ← take [.lp] t
    let t ← same e t
    pure (true,← take [.rp,.rb] t)
  | _ =>
    let t ← same e ts
    pure (false,← take [.rb] t)

def target (isClass : Bool) : Tokens → Option (Bool × Tokens)
  | .plain ⟨.word "c",_⟩::t => if isClass then some (false,t) else none
  | .plain ⟨.word "C",_⟩::t => if isClass then some (true,t) else none
  | .plain ⟨.word "o",_⟩::t => if isClass then none else some (false,t)
  | _ => none

def operation : Tokens → Option (Operation × Tokens)
  | .plain ⟨.assign,_⟩::t => do
    let (v,t) ← literal false t
    pure (.write v,t)
  | .plain ⟨.lp,_⟩::.plain ⟨.rp,_⟩::t => some (.call,t)
  | t => some (.read,t)

def assertion (e : Expr) (isClass : Bool) (ts : Tokens) : Option (Assertion × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let (st,t) ← target isClass t
  let t ← take [.lb] t
  let (explicit,t) ← reference e t
  let (op,t) ← operation t
  let t ← take [.comma] t
  let (expected,t) ← literal false t
  pure (⟨st,explicit,op,expected⟩,← take [.rp,.semi] t)

def statements (e : Expr) (isClass : Bool) : Nat → Tokens → Option (List Assertion)
  | _,[] => some []
  | 0,_::_ => none
  | n+1,c::cs => do
    let (a,t) ← assertion e isClass (c::cs)
    pure (a::(← statements e isClass n t))

inductive Complete (e : Expr) (isClass : Bool) : Tokens → List Assertion → Prop
  | done : Complete e isClass [] []
  | step : assertion e isClass (x::xs) = some (a,rest) →
    Complete e isClass rest tail → Complete e isClass (x::xs) (a::tail)

theorem complete {e c n ts a} (ok : statements e c n ts = some a) : Complete e c ts a := by
  induction n generalizing ts a with
  | zero => cases ts <;> cases ok; exact .done
  | succ _ ih =>
    cases ts with
    | nil => cases ok; exact .done
    | cons =>
      rw [statements] at ok
      obtain ⟨⟨_,_⟩,seen,ok⟩ := splitBind ok
      obtain ⟨_,next,ok⟩ := splitBind ok
      cases ok
      exact .step seen (ih next)

end Read

def parse (ts : Tokens) : Option Program := do
  let (e,p,t) ← Read.declaration ts
  let a ← Read.statements e p.staticMember.isSome (t.length+1) t
  guard (p.staticMember.isSome || !p.instanceMember.inherited)
  guard (!a.isEmpty)
  pure ⟨e,p,a⟩

theorem decoded {ts p} (ok : parse ts = some p) :
    ∃ rest, Read.declaration ts = some (p.expression,p.layout,rest) ∧
      Read.Complete p.expression p.layout.staticMember.isSome rest p.statements ∧
      p.layout.Valid ∧ p.statements ≠ [] := by
  obtain ⟨⟨e,l,t⟩,decl,ok⟩ := splitBind ok
  obtain ⟨as,all,ok⟩ := splitBind ok
  obtain ⟨_,valid,ok⟩ := splitBind ok
  obtain ⟨_,someAs,ok⟩ := splitBind ok
  cases ok
  refine ⟨t,decl,Read.complete all,?_,?_⟩
  · change Layout.Valid l
    intro h
    simp only [h] at valid
    cases i : l.instanceMember.inherited
    · rfl
    · rw [i] at valid
      cases valid
  · change as ≠ []
    intro h
    rw [h] at someAs
    cases someAs

end JsProof.Test262.ComputedPower
