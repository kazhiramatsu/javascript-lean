import Test262ClassBoundBuild

/-!
Assertions read both operands after all earlier effects. Only names
saved by successful bound constructions are valid observation targets.
A failure to model a call is never used as a throw.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBound
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ClassDefault (Machine argument Class Term)
open ObjectBox (World)
open AssignmentProperty (Layout)
open CompoundAccess (plain)

def observe (s : State) (x : String) (lhs rhs : Term) : Option State := do
  guard (s.results.contains x)
  let _ ← ClassDefault.observe s.env lhs rhs
  return s

def Observed (s t : State) (x : String) (lhs rhs : Term) :=
  s.results.contains x = true ∧ ClassDefault.Observed s.env lhs rhs s.env ∧ t = s

def run (p : Program) (s : State) : Cmd → Option State
  | .bind x args => bind p s x args
  | .call x args => call s x args
  | .create x fn args => create p s x fn args
  | .field x prop v => observe s x (.property x (key prop)) (.value v)
  | .proto x => observe s x (.prototypeOf x false) (.property p.child (key "prototype"))

def Step (p : Program) (s t : State) : Cmd → Prop
  | .bind x args => Bound p s t x args
  | .call x args => Rejected s t x args
  | .create x fn args => Created p s t x fn args
  | .field x prop v => Observed s t x (.property x (key prop)) (.value v)
  | .proto x => Observed s t x (.prototypeOf x false) (.property p.child (key "prototype"))

def execute (p : Program) (s : State) : List Cmd → Option State
  | [] => some s
  | c::cs => do execute p (← run p s c) cs

inductive Steps (p : Program) : State → List Cmd → State → Prop
  | done : Steps p s [] s
  | more : Step p s t c → Steps p t cs z → Steps p s (c::cs) z

def Program.run (p : Program) : Option State := do execute p (← initial p) p.cmds
def Program.both (p : Program) := p.run.isSome

def Passed (p : Program) (z : State) :=
  ∃ s, initial p = some s ∧ Steps p s p.cmds z

variable {p : Program} {s t z : State} {c : Cmd} {cs : List Cmd}

theorem observed {x l r} (ok : observe s x l r = some t) : Observed s t x l r := by
  obtain ⟨_,known,more⟩ := unpack ok
  obtain ⟨_,checked,done⟩ := unpack more
  cases done
  have h := ClassDefault.observed_iff.mp checked
  exact ⟨guarded known,⟨rfl,h.2⟩,rfl⟩

theorem step (ok : run p s c = some t) : Step p s t c := by
  cases c with
  | bind => exact bound ok
  | call => exact call_rejected ok
  | create => exact created ok
  | field | proto => exact observed ok

theorem steps (ok : execute p s cs = some z) : Steps p s cs z := by
  induction cs generalizing s with
  | nil => cases ok;exact .done
  | cons _ _ ih =>
    obtain ⟨_,one,rest⟩ := unpack ok
    exact .more (step one) (ih rest)

theorem check (ok : p.both = true) : ∃ z, Passed p z := by
  cases hit : p.run with
  | none => rw [Program.both,hit] at ok;cases ok
  | some =>
    obtain ⟨_,setup,ran⟩ := unpack hit
    exact ⟨_,_,setup,steps ran⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p z, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p z

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  obtain ⟨z,ran⟩ := check checked
  exact ⟨ts,p,z,lexedWith lexAll bind comment lex mode,read,ran⟩
end JsProof.Test262.ClassBound
