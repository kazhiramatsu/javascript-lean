import Test262ClassScheduleRead

/-!
Slot updates use the existing post-increment and compound assignment
rules. Both the updated state and the expression value are retained.
A helper with no return produces undefined. A throwing helper creates a
fresh Test262Error with the right constructor.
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
open ClassDefinition (capture stage)

def increment : Objects.Update.Operation := ⟨.inc,.after⟩
def counter (n : Nat) := Compound.actions "x" (.literal (num n))

def eval (h : World) : Expression → Option (Outcome State V)
  | .value v => some (.normal v,h)
  | .read x => do return (.normal (← ObjectBox.lookup h x),h)
  | .post x => do
    let .primitive (.number _) ← ObjectBox.lookup h x | none
    Objects.Update.run (Update.actions ⟨x,[]⟩) increment h
  | .setFlag value => do
    let (.normal (),t) ← Compound.write h "neverExecuted" (flag value) | none
    return (.normal (flag value),t)
  | .step n => do
    let (.normal _,t) ← Objects.Compound.run (counter n) (.binary .add) h | none
    return (.normal .undef,t)
  | .raise => do
    let (err,t) ← SuperErrors.fresh h SuperErrors.testCtor
    return (.throwValue err,t)

def init (h : World) (_ : ObjectId) (expr : Expression) := eval h expr

variable {x : String} {h t u w : World} {v : V} {n : Nat}

theorem post_iff : eval h (.post x) = some (.normal v,t) ↔
    ∃ a, ObjectBox.lookup h x = some (.primitive (.number a)) ∧
      Objects.Update.Executes (Update.actions ⟨x,[]⟩) increment h (.normal v,t) := by
  constructor
  · intro ok
    obtain ⟨raw,read,ran⟩ := unpack ok
    cases raw with
    | primitive d =>
      cases d <;> try cases ran
      exact ⟨_,read,Objects.Update.run_iff.mp ran⟩
    | _ => cases ran
  · rintro ⟨_,read,ran⟩
    exact repack read (Objects.Update.run_iff.mpr ran)

theorem step_iff : eval h (.step n) = some (.normal v,t) ↔
    v = .undef ∧ ∃ updated, Objects.Compound.Executes (counter n) (.binary .add) h (.normal updated,t) := by
  constructor
  · intro ok
    obtain ⟨⟨tag,_⟩,ran,done⟩ := unpack ok
    cases tag <;> cases done
    exact ⟨rfl,_,Objects.Compound.run_iff.mp ran⟩
  · rintro ⟨rfl,_,ran⟩
    exact repack (Objects.Compound.run_iff.mpr ran) rfl

theorem raise_iff : eval h .raise = some (.throwValue v,t) ↔
    SuperErrors.fresh h SuperErrors.testCtor = some (v,t) := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,raised,done⟩ := unpack ok
    cases done
    exact raised
  · intro ok
    exact repack ok rfl

def selected (stat : Bool) (ps : List Saved) := ps.filter (fun p => p.isStatic == stat)

def captureFields (h : World) (xs : List Item) : Option (List Saved × World) := do
  let (.normal ps,t) ← capture plain eval h xs | none
  return (ps,t)

def applyFields (stat : Bool) (id : ObjectId) (h : World) (ps : List Saved) : Option World := do
  let (.normal (),t) ← stage stat init id h ps | none
  return t

theorem capture_iff {xs : List Item} {ps : List Saved} :
    captureFields h xs = some (ps,t) ↔ Captured plain eval h xs ps t := by
  constructor
  · intro ok
    obtain ⟨⟨tag,_⟩,ran,done⟩ := unpack ok
    cases tag <;> cases done
    exact ClassDefinition.captured_iff.mp ran
  · intro ok
    exact repack (ClassDefinition.captured_iff.mpr ok) rfl

theorem applied_iff {ps : List Saved} {id : ObjectId} {stat : Bool} :
    applyFields stat id h ps = some t ↔ Filled init id h (selected stat ps) t := by
  constructor
  · intro ok
    obtain ⟨⟨tag,_⟩,ran,done⟩ := unpack ok
    cases tag <;> cases done
    exact ClassDefinition.filled_iff.mp ran
  · intro ok
    exact repack (ClassDefinition.filled_iff.mpr ok) rfl
end JsProof.Test262.ClassSchedule
