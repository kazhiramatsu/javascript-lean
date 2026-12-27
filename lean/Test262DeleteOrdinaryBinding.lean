import Test262DeleteOrdinaryRealm

/-!
Identifier operands resolve without GetValue. A member first evaluates
its base using ordinary GetValue. A stored result captures d before
performing deletion through the selected environment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DeleteOrdinary
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Expression)
open Objects.Compound.Env (Record)
open CompoundAccess (constant require_eq)
open AssignmentVariable (global scope ctx)

def hooks : Deletion.Hooks State Record where
  property := CompoundAccess.plain
  referenceError := CompoundEnv.referenceError
  deleteBinding h r name := match r with
    | .object id _ => Deletion.remove h id (.string name)
    | .frame _ => none

def binding (name : String) (env : List Record) : Deletion.Evaluation State Record := fun h =>
  let c := ctx false name
  Objects.Compound.chain (Objects.Compound.Env.resolve c h env) fun owner t =>
    match owner with
    | none => some (.normal (.unresolvable c.name),t)
    | some r => some (.normal (.binding r c.name),t)

def Ref.evaluate (strict : Bool) (env : List Record) : Ref → Deletion.Evaluation State Record
  | .name x => if strict then fun _ => none else binding x env
  | .member x k => Deletion.computed (AssignmentVariable.read strict x) (constant k)

def Ref.run (strict : Bool) (env : List Record) (ref : Ref) :=
  Deletion.run hooks strict (ref.evaluate strict env)

def Ref.Deleted (strict : Bool) (env : List Record) (ref : Ref) :=
  Deletion.Deletes hooks strict (ref.evaluate strict env)

def storeActions (strict : Bool) (env : List Record) (ref : Ref) :=
  Objects.Assignment.Env.actions (ctx strict "d") global env fun h _ =>
    (ref.run strict env h).map (Outcome.map flag)

def store (strict : Bool) (env : List Record) (ref : Ref) (h : World) : Option World := do
  let (.normal _,t) ← Objects.Assignment.run (storeActions strict env ref) h | none
  return t

def Stored (strict : Bool) (env : List Record) (ref : Ref) (h z : World) : Prop :=
  ∃ owner t result u,
    Objects.Compound.Env.Resolves (ctx strict "d") h env (.normal owner,t) ∧
    ref.Deleted strict env t (.normal result,u) ∧
    Objects.Assignment.Env.write (ctx strict "d") global u owner (flag result) = some (.normal (),z)

variable {strict : Bool} {env : List Record} {h t z : World} {ref : Ref} {name : String}
  {r : Record} {id : ObjectId} {withScope : Bool}

theorem store_iff : store strict env ref h = some z ↔ Stored strict env ref h z := by
  unfold store
  constructor
  · intro ok
    obtain ⟨⟨exit,_⟩,ran,done⟩ := unpack ok
    cases exit <;> try cases done
    obtain ⟨owner,t,u,first,rhs,write⟩ := Objects.Assignment.normal_iff.mp
      (Objects.Assignment.run_iff.mp ran)
    obtain ⟨⟨status,_⟩,deleted,same⟩ := Assign.map_some rhs
    cases status <;> cases same
    exact ⟨owner,t,_,_,Objects.Compound.Env.resolve_iff.mp first,
      Deletion.run_iff.mp deleted,write⟩
  · rintro ⟨owner,t,result,u,first,deleted,write⟩
    have eq : (ref.run strict env t).map (Outcome.map flag) = some (.normal (flag result),u) := by
      rw [Ref.run,Deletion.run_iff.mpr deleted];rfl
    refine repack (x := (.normal (flag result),z)) (Objects.Assignment.run_iff.mpr ?_) rfl
    exact (Objects.Assignment.Env.fixed first).mpr ⟨u,eq,write⟩

theorem unbound (absent : Objects.Compound.Env.Resolves (ctx false name) h env (.normal none,t)) :
    Ref.run false env (.name name) h = some (.normal true,t) := by
  unfold Ref.run
  rw [Deletion.run,Ref.evaluate]
  change Objects.Compound.chain (binding name env h) _ = _
  rw [binding]
  dsimp only
  rw [Objects.Compound.Env.resolve_iff.mpr absent]
  rfl

theorem selected
    (present : Objects.Compound.Env.Resolves (ctx false name) h env
      (.normal (some (.object id withScope)),t)) :
    Ref.run false env (.name name) h = Deletion.remove t id (key name) := by
  unfold Ref.run
  rw [Deletion.run,Ref.evaluate]
  change Objects.Compound.chain (binding name env h) _ = _
  rw [binding]
  dsimp only
  rw [Objects.Compound.Env.resolve_iff.mpr present]
  rfl

theorem no_strict_name (h : World) (env : List Record) (x : String) :
    Ref.run true env (.name x) h = none := rfl
end JsProof.Test262.DeleteOrdinary
