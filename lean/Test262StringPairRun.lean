import Test262StringPairCompare

/-!
ECMA-262 16th edition §§14.2.3, 14.3.2, 14.6, 16.1. A var declaration yields empty completion and preserves the previous Script value. A false if with no alternative updates empty to undefined. Failure or an unresolved operand has no successful transition. The finite names admitted by the reader are fresh on the global object. Lookup abstracts repeated declarations by retaining the most recent binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringPair
open Values (Text Number)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (ObjectId Key)
open StringScripts (World getter)
open StringCreation (strictText typeName realm)

inductive Statement where
  | declare (x : String) (rhs : Init)
  | ensure (left : Operand) (op : Comparison) (right : Operand)
  deriving Lean.ToExpr

abbrev Program := List Statement

structure Frame where
  heap : World
  bindings : Env
  completion : V

def start (strict : Bool) : Frame :=
  ⟨StringCreation.initial,[],if strict then str "use strict" else .undef⟩

def Frame.store (f : Frame) (x : String) (out : V × World) : Frame :=
  ⟨out.2,(x,out.1)::f.bindings,f.completion⟩

def Frame.guarded (f : Frame) (next : World) : Frame :=
  ⟨next,f.bindings,.undef⟩

def step (f : Frame) : Statement → Option Frame
  | .declare x rhs => do pure (f.store x (← evaluate f.heap rhs))
  | .ensure left op right => do
    let (a,h) ← operand f.bindings f.heap left
    let (b,t) ← operand f.bindings h right
    pure (f.guarded (← compareValues t a b op))

inductive Step (f : Frame) : Statement → Frame → Prop where
  | declare : Evaluated f.heap rhs out → Step f (.declare x rhs) (f.store x out)
  | ensure : Obtained f.bindings f.heap left (a,h) →
      Obtained f.bindings h right (b,t) → Compared t a b op u →
      Step f (.ensure left op right) (f.guarded u)

theorem step_iff : step f stmt = some result ↔ Step f stmt result := by
  constructor
  · intro ok
    cases stmt with
    | declare =>
      obtain ⟨_,rhs,done⟩ := unpack ok
      cases done
      exact .declare (evaluate_iff.mp rhs)
    | ensure =>
      obtain ⟨⟨_,_⟩,left,rest⟩ := unpack ok
      obtain ⟨⟨_,_⟩,right,rest⟩ := unpack rest
      obtain ⟨_,compared,done⟩ := unpack rest
      cases done
      exact .ensure (operand_iff.mp left) (operand_iff.mp right) (compare_iff.mp compared)
  · intro ok
    cases ok with
    | declare rhs => exact repack (evaluate_iff.mpr rhs) rfl
    | ensure left right compared =>
      exact repack (operand_iff.mpr left)
        (repack (operand_iff.mpr right) (repack (compare_iff.mpr compared) rfl))

def runFrom (f : Frame) : Program → Option Frame
  | [] => some f
  | stmt::xs => do runFrom (← step f stmt) xs

inductive Steps : Frame → Program → Frame → Prop where
  | nil : Steps f [] f
  | cons : Step f stmt t → Steps t xs u → Steps f (stmt::xs) u

theorem runFrom_iff : runFrom f p = some t ↔ Steps f p t := by
  constructor
  · intro ok
    induction p generalizing f with
    | nil => cases ok; exact .nil
    | cons stmt xs ih =>
      obtain ⟨_,first,tail⟩ := unpack ok
      exact .cons (step_iff.mp first) (ih tail)
  · intro steps
    induction steps with
    | nil => rfl
    | cons first _ ih => exact repack (step_iff.mpr first) ih

def run (strict : Bool) (p : Program) := runFrom (start strict) p
def Runs (strict : Bool) (p : Program) (last : Frame) := Steps (start strict) p last

theorem run_iff : run mode p = some last ↔ Runs mode p last := runFrom_iff

theorem deterministic (a : Runs mode p u) (b : Runs mode p v) : u = v :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def sawGuard : Program → Bool
  | [] => false
  | .ensure .. :: _ => true
  | .declare .. :: xs => sawGuard xs

theorem completion (steps : Steps f p t) :
    t.completion = if sawGuard p then .undef else f.completion := by
  induction steps with
  | nil => rfl
  | @cons _ stmt _ xs _ first _ ih =>
    rw [ih]
    cases first with
    | declare => rfl
    | ensure => cases h : sawGuard xs <;> rfl

theorem only_vars (ok : Runs mode p last) (vars : sawGuard p = false) :
    last.completion = if mode then str "use strict" else .undef := by
  rw [completion ok,vars]; rfl

theorem checked_completion (ok : Runs mode p last) (found : sawGuard p = true) :
    last.completion = .undef := by
  rw [completion ok,found]; rfl

theorem ensure_keeps_bindings (transition : Step f (.ensure l cmp r) t) :
    t.bindings = f.bindings ∧ t.completion = .undef := by
  cases transition
  exact ⟨rfl,rfl⟩

end JsProof.Test262.StringPair
