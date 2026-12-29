import Test262ModuleComponentQueue

/-!
The join first visits the middle module. Its pending dependency leaves
the next sibling free to run. Upon completion of the starter the middle
body is now eligible, followed by its parent. The first property read
activates the deferred module in between the two surrounding writes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleComponent
open ModuleSync (ready demand)

inductive Stage where
  | linked
  | suspended (events : Log)
  | waiting (owner : String) (events : Log)
  | resumed (owner : String) (events : Log)
  | joined (events : Log)
  | done (events : Log)
  deriving Repr

def activate (p : Program) (xs : Log) : Option Stage := do
  let (.ok (.scalar .undef),⟨events,some (.ok ())⟩) ← demand (p.inputs true) p.middle.code.dep
    (operation p.middle.code.key p.leaf.code.event)
    ⟨xs ++ [p.middle.code.before],none⟩ | none
  return .joined (events ++ [p.middle.code.after,p.join.code.event])

def advance (p : Program) : Stage → Queue.Turn → Option Stage
  | .linked,.synchronous =>
    some (.suspended [p.member.code.event,p.starter.code.before])
  | .suspended xs,.release => do
    let [owner] ← p.dependencies | none
    return .waiting owner (xs ++ [p.release.code.event])
  | .waiting owner xs,.resumed =>
    some (.resumed owner (xs ++ [p.starter.code.after]))
  | .resumed owner xs,.ancestors =>
    if owner = p.starter.name then activate p xs else none
  | .joined xs,.inspected => some (.done xs)
  | _,_ => none

def run (p : Program) (already lastFirst : Bool) : Option Stage := do
  let turns ← Queue.trace already lastFirst
  turns.foldlM (advance p) .linked

def output (p : Program) : Log :=
  [p.member.code.event,p.starter.code.before,p.release.code.event,p.starter.code.after,
   p.middle.code.before,p.leaf.code.event,p.middle.code.after,p.join.code.event]

theorem activated {p : Program}
    (allow : ready (p.inputs true) p.middle.code.dep = some true)
    (ordinary : p.middle.code.key ≠ "then") (xs) :
    activate p xs = some (.joined ((xs ++ [p.middle.code.before] ++ [p.leaf.code.event]) ++
      [p.middle.code.after,p.join.code.event])) := by
  unfold activate
  rw [read_once allow ordinary]
  rfl

theorem waiting {p : Program} (waits : p.dependencies = some [p.starter.name]) (xs) :
    advance p (.suspended xs) .release =
      some (.waiting p.starter.name (xs ++ [p.release.code.event])) := by
  rw [advance,waits]
  rfl

theorem executed {p : Program}
    (waits : p.dependencies = some [p.starter.name])
    (allow : ready (p.inputs true) p.middle.code.dep = some true)
    (ordinary : p.middle.code.key ≠ "then") (already lastFirst : Bool) :
    run p already lastFirst = some (.done (output p)) := by
  unfold run
  rw [Queue.sameTurns]
  change List.foldlM (advance p)
    (.suspended [p.member.code.event,p.starter.code.before])
    [.release,.resumed,.ancestors,.inspected] = _
  rw [List.foldlM_cons,waiting waits]
  change List.foldlM (advance p)
    (.resumed p.starter.name [p.member.code.event,p.starter.code.before,
      p.release.code.event,p.starter.code.after]) [.ancestors,.inspected] = _
  rw [List.foldlM_cons,advance,ite_eq_left rfl,activated allow ordinary]
  rfl

theorem no_middle_before_resume (p : Program) (x xs) :
    advance p (.waiting x xs) .ancestors = none := rfl

theorem wrong_root (p : Program) {x} (h : x ≠ p.starter.name) (xs) :
    advance p (.resumed x xs) .ancestors = none := by rw [advance,ite_eq_right h]

end JsProof.Test262.ModuleComponent
