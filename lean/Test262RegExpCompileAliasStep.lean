import Test262RegExpCompileAliasValue

/-! Every comparison resolves the right-hand operand in the state
left by the first expression. The write back to a binding preserves
all regexp records, including records no longer directly referenced. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileAlias
open Objects
open RegExpRecompile (Machine Action)
open RegExpBirth (lookup)

def assign (m : Machine) (name : String) (rhs : Expression) : Option Machine := do
  let old ← current m name
  let (i,t) ← evaluate m rhs
  put t name old i

def Assigned (m : Machine) (name : String) (rhs : Expression) (t : Machine) :=
  ∃ old i u, Current m name old ∧ Evaluated m rhs i u ∧ Put u name old i t

theorem assigned (ok : assign m name rhs = some t) : Assigned m name rhs t := by
  obtain ⟨old,ref,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨i,u⟩,init,done⟩ := Assign.bind_some_iff.mp rest
  exact ⟨old,i,u,located ref,evaluated init,put_ok done⟩

def identity (m : Machine) (first : Expression) (name : String) : Option Machine := do
  let (i,t) ← evaluate m first
  let j ← reference t name
  if i = j then some t else none

def Identical (m : Machine) (first : Expression) (name : String) (t : Machine) :=
  ∃ i, Evaluated m first i t ∧ Read t name i

theorem identical (ok : identity m first name = some t) : Identical m first name t := by
  obtain ⟨⟨i,u⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨j,ref,done⟩ := Assign.bind_some_iff.mp rest
  split at done
  next eq => cases done;cases eq;exact ⟨i,evaluated hit,read ref⟩
  next => cases done

inductive Statement where
  | assign (name : String) (rhs : Expression)
  | same (first : Expression) (second : String)
  | action (name : String) (a : Action)
  | evaluate (expr : Expression)
  deriving Lean.ToExpr

def step (m : Machine) : Statement → Option Machine
  | .assign name rhs => assign m name rhs
  | .same x name => identity m x name
  | .action name a => do
    let .object i ← current m name | none
    RegExpRecompile.step name i m (.action a)
  | .evaluate x => do
    let (_,t) ← evaluate m x
    return t

inductive Step (m : Machine) : Statement → Machine → Prop where
  | assign : Assigned m name rhs t → Step m (.assign name rhs) t
  | same : Identical m x name t → Step m (.same x name) t
  | action : Current m name (.object i) → RegExpRecompile.Step name i m (.action a) t →
      Step m (.action name a) t
  | evaluate : Evaluated m x i t → Step m (.evaluate x) t

theorem stepped (ok : step m c = some t) : Step m c t := by
  cases c with
  | assign => exact .assign (assigned ok)
  | same => exact .same (identical ok)
  | action =>
    obtain ⟨v,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | object => exact .action (located hit) (RegExpRecompile.stepped done)
    | _ => cases done
  | evaluate =>
    obtain ⟨⟨_,_⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .evaluate (evaluated hit)

end JsProof.Test262.RegExpCompileAlias
