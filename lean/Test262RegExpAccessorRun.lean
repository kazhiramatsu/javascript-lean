import Test262RegExpAccessorOrder

/-! Each assertion executes a fresh zero-argument callback. Its
body neither catches errors nor evaluates anything after the entered
RegExp operation. The harness checks the constructor reached from
the actual thrown object, then resumes on that object's heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpAccessor
open Objects
open StringScripts (World)
open RegExpFlagError (Target received)
open RegExpMark (RHS Assigned assign assigned)
open RegExpModifier (ctorName)
open RegExpMatch (Lookup)

structure Probe where
  marker : RHS
  mode : RegExpDispatch.Mode
  expected : Target
  deriving Lean.ToExpr

structure Program where
  definitions : List Definition
  probes : List Probe
  deriving Lean.ToExpr

def step (ms : Methods) (h : World) (p : Probe) : Option World := do
  let t ← assign receiver h ⟨.marker,p.marker⟩
  if ctorName.check t && marked t then
    let (i,u) ← stop ms t p.mode
    if (received p.expected i).check u then return u else none
  else none

def Observed (ms : Methods) (h : World) (p : Probe) (u : World) :=
  ∃ t i, Assigned receiver h ⟨.marker,p.marker⟩ t ∧ ctorName.Read t ∧ marked t = true ∧
    Stopped ms t p.mode i u ∧
    (∀ slots, RegExpDispatch.Ran (ops ms) slots p.mode t receiver .undef
      (.throwValue (.object i),u)) ∧
    (received p.expected i).Read u

theorem observed (ok : step ms h p = some u) : Observed ms h p u := by
  obtain ⟨t,edited,tail⟩ := Assign.bind_some_iff.mp ok
  split at tail
  next yes =>
    obtain ⟨name,marker⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨⟨i,x⟩,ended,rest⟩ := Assign.bind_some_iff.mp tail
    dsimp only at rest
    split at rest
    next known =>
      cases rest
      have path := stopped ended
      exact ⟨t,i,assigned edited,Lookup.read name,marker,path,path.dispatched marker,Lookup.read known⟩
    next => cases rest
  next => cases tail

def run (ms : Methods) : World → List Probe → Option World
  | h,[] => some h
  | h,p :: ps => do run ms (← step ms h p) ps

inductive Ran (ms : Methods) : World → List Probe → World → Prop where
  | done : Ran ms h [] h
  | next : Observed ms h p t → Ran ms t ps u → Ran ms h (p :: ps) u

theorem ran (ok : run ms h ps = some u) : Ran ms h ps u := by
  induction ps generalizing h with
  | nil => cases ok;exact .done
  | cons p ps ih =>
    obtain ⟨_,one,more⟩ := Assign.bind_some_iff.mp ok
    exact .next (observed one) (ih more)

def execute (p : Program) : Option World := do
  let (ms,h) ← install [] first.2 p.definitions
  run ms h p.probes

def check (p : Program) := (execute p).isSome

def Verified (p : Program) :=
  ∃ ms h u, Setup p.definitions ms h ∧ Ran ms h p.probes u

theorem verified (ok : check p = true) : Verified p := by
  cases hit : execute p with
  | none => rw [check,hit] at ok;cases ok
  | some u =>
    obtain ⟨⟨ms,h⟩,ready,done⟩ := Assign.bind_some_iff.mp hit
    exact ⟨ms,h,u,setup ready,ran done⟩

end JsProof.Test262.RegExpAccessor
