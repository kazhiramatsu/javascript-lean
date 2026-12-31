import Test262FunctionComputedNameProbe

/-! All queries in both parts are checked on their respective snapshots. Allocations private to descriptor checks do not enter the tested bindings. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionComputedName
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (infoName)

def queries (s : Scene) : List Query → Option Unit
  | [] => some ()
  | q::qs => do
    let _ ← query s q
    queries s qs

theorem checked {s qs u} (ok : queries s qs = some u) :
    ∀ q ∈ qs, Matched s q := by
  induction qs with
  | nil => intro _ mem;cases mem
  | cons q qs ih =>
    obtain ⟨_,hit,r⟩ := Assign.bind_some_iff.mp ok
    intro z mem
    cases mem with
    | head => exact matched hit
    | tail _ m => exact ih r _ m

def execute (p : Program) : Option Unit := do
  let s ← plainObject p.objectEntries
  let _ ← queries (.literal s) p.objectChecks
  let c ← classValue s p.classEntries
  let r ← construct c p.classEntries
  queries (.ready r) p.classChecks

def Verified (p : Program) :=
  ∃ s c r, Entries objectHosts p.objectEntries objectState s ∧
    (∀ q ∈ p.objectChecks, Matched (.literal s) q) ∧
    ClassBuilt s p.classEntries c ∧ Constructed c p.classEntries r ∧
    ∀ q ∈ p.classChecks, Matched (.ready r) q

theorem verified_run {p u} (ok : execute p = some u) : Verified p := by
  obtain ⟨s,built,n⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,a,n⟩ := Assign.bind_some_iff.mp n
  obtain ⟨c,cl,n⟩ := Assign.bind_some_iff.mp n
  obtain ⟨r,made,b⟩ := Assign.bind_some_iff.mp n
  exact ⟨s,c,r,installed built,checked a,class_built cl,constructed made,checked b⟩

end JsProof.Test262.FunctionComputedName
