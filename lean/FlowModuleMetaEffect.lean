import FlowModuleMetaTerm

/-!
The prototype operation selects an object or null and checks the
ordinary prototype operation's completion. Initialization writes the
assigned value into the environment produced by the right operand.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleMetaComposition
open ModuleMeta (World Action)
open ModuleLocals (query commit record query_eq commit_eq after_query)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open ModuleMeta (Term Change ensure)

def prototype (owner : String) (s : World) : Option String → Option (Option Nat)
  | none => some none
  | some x => do
    let .object id ← ModuleMeta.read s owner x | none
    some (some id)

def mutate (owner : String) : Change → Code Unit
  | .put key v => edit owner (ModuleMeta.putData · key v)
  | .prevent => edit owner fun o => some {o with extensible := false}
  | .seal => edit owner fun o => some (Objects.Integrity.protect .sealed o)
  | .freeze => edit owner fun o => some (Objects.Integrity.protect .frozen o)
  | .setPrototype name =>
    (acquire owner).bind fun id =>
      (query fun s => prototype owner s name).bind fun parent =>
        .read fun s => fetch (Objects.Prototypes.set s.objects.heap id parent) fun
          | (.normal true,h) => .write {s with objects := {s.objects with heap := h}} (.done ())
          | _ => .blocked "prototype update"

def initializer (owner : String) : Option Term → Code Objects.Value
  | some t => eval owner t
  | none =>
    .read fun s =>
      let (id,h) := s.objects.heap.allocate { prototype := some 0 }
      .write {s with objects := {s.objects with heap := h}} (.done (.object id))

def perform (owner : String) : ModuleMeta.Effect → Code Unit
  | .assign x rhs =>
    .read fun s =>
      let key := Modules.Binding.mk owner x
      match ModuleLive.slot key s.locals with
      | some (.direct true (some (.scalar .undef))) =>
        (initializer owner rhs).bind fun v => record fun t => {t with assigned := (key,v)::t.assigned}
      | _ => .blocked "expected var binding"
  | .mutate c => mutate owner c
  | .observe t =>
    (test owner t).bind fun ok =>
      insist ok (record fun s => {s with checks := s.checks + 1})
  | .evaluate t => (eval owner t).bind fun _ => .done ()

theorem prototype_eq (owner : String) (name : Option String) (s : World) (objects : ModuleMeta.State) :
    prototype owner {s with objects} name = prototype owner s name := by
  cases name <;> rfl

theorem mutate_eq (owner : String) (change : Change) (s : World) :
    effect (mutate owner change) s = (ModuleMeta.mutate s owner change).map (Prod.mk ()) := by
  cases change with
  | setPrototype name =>
    rw [mutate,Flow.Linear.sequence,acquired,ModuleMeta.mutate]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [after_query,prototype_eq]
    cases name with
    | none =>
      dsimp only [prototype,Option.bind_eq_bind,Option.bind]
      rw [effect]
      cases Objects.Prototypes.set (ensure s.objects owner).2.heap (ensure s.objects owner).1 none with
      | none => rfl
      | some out =>
        rcases out with ⟨status,h⟩
        cases status with
        | normal b => cases b <;> rfl
        | _ => rfl
    | some x =>
      dsimp only [prototype,Option.bind_eq_bind,Option.bind]
      cases ModuleMeta.read s owner x with
      | none => rfl
      | some v =>
        cases v with
        | object i =>
          dsimp only
          rw [effect]
          cases Objects.Prototypes.set (ensure s.objects owner).2.heap
              (ensure s.objects owner).1 (some i) with
          | none => rfl
          | some out =>
            rcases out with ⟨status,h⟩
            cases status with
            | normal b => cases b <;> rfl
            | _ => rfl
        | _ => rfl
  | _ => exact edit_eq _ _ _

theorem perform_eq (owner : String) (op : ModuleMeta.Effect) (s : World) :
    effect (perform owner op) s = (ModuleMeta.perform owner s op).map (Prod.mk ()) := by
  cases op with
  | assign x rhs =>
    rw [perform,effect,ModuleMeta.perform.eq_def]
    dsimp only
    rcases ModuleLive.slot ⟨owner,x⟩ s.locals with _|⟨_|_,_|_⟩|⟨_⟩ <;> try rfl
    rename_i v
    cases v <;> try rfl
    rename_i d
    cases d <;> try rfl
    dsimp only
    rw [Flow.Linear.sequence]
    cases rhs with
    | none => rfl
    | some t =>
      rw [initializer,eval_eq]
      dsimp only
      rcases ModuleMeta.eval s owner t with _|⟨_,_⟩ <;> rfl
  | mutate => exact mutate_eq _ _ _
  | observe t =>
    rw [perform,Flow.Linear.sequence,test_eq,ModuleMeta.perform]
    rcases ModuleMeta.test s owner t with _|⟨_|_,_⟩ <;> rfl
  | evaluate t =>
    rw [perform,Flow.Linear.sequence,eval_eq,ModuleMeta.perform]
    rcases ModuleMeta.eval s owner t with _|⟨_,_⟩ <;> rfl

end JsProof.Test262.ModuleMetaComposition
