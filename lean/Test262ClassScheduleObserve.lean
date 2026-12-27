import Test262ClassScheduleRealm

/-!
Destructive propertyHelper observations use the pinned trial rule and
the ordinary write/read/restore/delete semantics. Own-property checks
do not invoke the property being inspected. A direct method invocation
also checks that no user property shadows the intrinsic.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassSchedule
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open Objects.ClassDefinition (Field Pending Captured Filled Interrupted)
open Classes.Fields (Scalar)
open ClassStatic (blank)

def lookup (h : World) (name : String) := ClassDefault.objectId h name

def own (h : World) (borrowed : Bool) (owner : String) (name : Text) : Option Bool := do
  let id ← lookup h owner
  if !borrowed then
    guard (decide (search h id (key "hasOwnProperty") h.nodes.length = some none))
  let o ← h.node id
  return (o.own (.string name)).isSome

def Probe.run (p : Probe) (h : World) : Option World := do
  let id ← lookup h p.target
  let datum ← p.wanted.datum
  let old := Objects.Value.primitive datum
  let test ← Classes.Fields.trial (some p.wanted) old
  CopyScripts.verify h id p.name old test

def Probed (p : Probe) (h t : World) :=
  ∃ id d test, lookup h p.target = some id ∧ p.wanted.datum = some d ∧
    Classes.Fields.trial (some p.wanted) (.primitive d) = some test ∧
    Objects.Value.primitive d ≠ test ∧
    CopyScripts.verify h id p.name (.primitive d) test = some t ∧
    ∀ call, CopyScripts.Probed call h id (.string p.name) (.primitive d) test t

variable {p : Probe} {h t : World}

theorem probe_iff : p.run h = some t ↔ Probed p h t := by
  constructor
  · intro ok
    obtain ⟨_,id,ok⟩ := unpack ok
    obtain ⟨_,old,ok⟩ := unpack ok
    obtain ⟨_,trial,seen⟩ := unpack ok
    exact ⟨_,_,_,id,old,trial,Classes.Fields.trial_different trial,seen,
      fun call => CopyScripts.verify_sound call seen⟩
  · rintro ⟨_,_,_,id,old,trial,_,seen,_⟩
    exact repack id (repack old (repack trial seen))

theorem Probed.after (ok : Probed p h t) :
    h.extra = t.extra ∧
    ∃ id o, lookup h p.target = some id ∧ t.node id = some o ∧ o.own (.string p.name) = none := by
  obtain ⟨id,_,_,target,_,_,_,seen,_⟩ := ok
  obtain ⟨same,_,_,o,_,node,gone,_⟩ := CopyScripts.verify_frame seen
  exact ⟨same.symm,id,o,target,node,gone⟩

def Machine.step (m : Machine) : Action → Option Machine
  | .store init x v => do
    guard (decide ((ObjectBox.lookup m.heap x).isNone = init))
    return {m with heap := put m.heap x v}
  | .parent => m.base
  | .define d => m.define d
  | .make dest name => m.construct dest name
  | .verify p => do
    let t ← p.run m.heap
    return {m with heap := t}
  | .same x v => do
    guard (decide (ObjectBox.lookup m.heap x = some v))
    return m
  | .own borrowed owner name value => do
    guard (decide (own m.heap borrowed owner name = some value))
    return m

def Step (m : Machine) : Action → Machine → Prop
  | .store init x v,n => (ObjectBox.lookup m.heap x).isNone = init ∧ {m with heap := put m.heap x v} = n
  | .parent,n => m.base = some n
  | .define d,n => Declared m d n
  | .make dest name,n => Constructed m dest name n
  | .verify p,n => ∃ t, Probed p m.heap t ∧ {m with heap := t} = n
  | .same x v,n => ObjectBox.lookup m.heap x = some v ∧ m = n
  | .own borrowed owner name value,n => own m.heap borrowed owner name = some value ∧ m = n

theorem check_eq {α : Type} {out result : α} {P : Prop} [Decidable P] :
    (do guard (decide P); pure out) = some result ↔ P ∧ out = result := by
  constructor
  · intro ok
    obtain ⟨_,seen,done⟩ := unpack ok
    exact ⟨of_decide_eq_true (guarded seen),Option.some.inj done⟩
  · rintro ⟨yes,rfl⟩
    rw [decide_eq_true yes];rfl

variable {m n : Machine} {a : Action}

theorem step_iff_action : m.step a = some n ↔ Step m a n := by
  cases a with
  | define d => exact declared_iff
  | make _ _ => exact constructed_iff
  | parent => exact Iff.rfl
  | store _ _ _ | same _ _ | own _ _ _ _ => exact check_eq
  | verify p =>
    constructor
    · intro ok
      obtain ⟨t,seen,done⟩ := unpack ok
      exact ⟨t,probe_iff.mp seen,Option.some.inj done⟩
    · rintro ⟨t,seen,rfl⟩
      exact repack (probe_iff.mpr seen) rfl

def execute (m : Machine) : List Action → Option Machine
  | [] => some m
  | action::rest => do execute (← m.step action) rest

inductive Executes : Machine → List Action → Machine → Prop where
  | done {m : Machine} : Executes m [] m
  | next {m n w : Machine} {a : Action} : Step m a n → Executes n rest w → Executes m (a::rest) w

theorem execute_iff {xs : List Action} : execute m xs = some n ↔ Executes m xs n := by
  induction xs generalizing m with
  | nil =>
    constructor
    · intro ok;cases ok;exact .done
    · intro ok;cases ok;rfl
  | cons a xs ih =>
    constructor
    · intro ok
      obtain ⟨_,step,rest⟩ := unpack ok
      exact .next (step_iff_action.mp step) (ih.mp rest)
    · intro ok
      cases ok with | next step rest => exact repack (step_iff_action.mpr step) (ih.mpr rest)
end JsProof.Test262.ClassSchedule
