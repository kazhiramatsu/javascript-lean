import JModelGeneratorLiteralCall
import Test262LiteralMethodObserve

/-!
Reserve a function and any iterator prototype before defining the home
property. The method table gains an entry only on successful definition.
A later read must recover the very same object identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.LiteralPlan
open Test262 LiteralMethod Flow.Linear AsyncMachine
open Objects (ObjectId Key)
open GeneratorMeta (ascii)

def define (id : ObjectId) (k : Key) (d : Objects.Properties.Fields) : Task Unit :=
  .read fun h => fetch (h.node id) fun before =>
    fetch (Objects.Properties.define before k d) fun after => .write (h.setNode id after) (.done ())

theorem define_eq (id : ObjectId) (k : Key) (d : Objects.Properties.Fields) (h : Store) :
    effect (define id k d) h = (put h id k d).map (Prod.mk ()) := by
  rw [define,effect,Flow.Linear.lookup,put]
  cases h.node id with
  | none => rfl
  | some o =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.lookup]
    cases Objects.Properties.define o k d <;> rfl

theorem defined {id : ObjectId} {k : Key} {d : Objects.Properties.Fields} {s t : Store} :
    Ends (define id k d) s () t ↔ Defined s id k d t := by
  rw [relation,runs_iff,define_eq,← put_iff]
  cases put s id k d with
  | none => constructor <;> intro bad <;> cases bad
  | some => constructor <;> intro same <;> cases same <;> rfl

def register (name : Values.Text) (c : Closure Body) : Task ObjectId :=
  (emit fun h => reserve h name c.arity c.kind).bind fun id =>
  (define c.home (.string name) (c.kind.fields id)).bind fun _ =>
    emit fun h => (id,{h with extra := {h.extra with methods := (id,c)::h.extra.methods}})

theorem registered (name : Values.Text) (c : Closure Body) (h : Store) :
    effect (register name c) h = add h name c := by
  rw [register,sequence,emit_effect,add,install]
  cases reserve h name c.arity c.kind with
  | mk id u =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [sequence,define_eq]
    cases put u c.home (.string name) (c.kind.fields id) <;> rfl

def install (home : ObjectId) (k : LiteralMethod.Kind) (name : String) (strict : Bool) (n : Nat)
    (body : Body) : Task ObjectId :=
  (register (ascii name) ⟨home,k,strict,n,body⟩).bind fun id =>
    .read fun h => fetch (refer h home (ascii name) k) fun f => insist (id == f) (.done f)

theorem install_eq (home : ObjectId) (k : LiteralMethod.Kind) (name : String) (strict : Bool)
    (n : Nat) (body : Body) (h : Store) :
    effect (install home k name strict n body) h = once h home k name strict n body := by
  rw [install,sequence,registered,once]
  cases add h (ascii name) ⟨home,k,strict,n,body⟩ with
  | none => rfl
  | some pair =>
    obtain ⟨id,u⟩ := pair
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [effect,Flow.Linear.lookup]
    cases refer u home (ascii name) k with
    | none => rfl
    | some f =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.test]
      cases id == f <;> rfl

theorem installed {home : ObjectId} {k : LiteralMethod.Kind} {name : String} {strict : Bool}
    {n : Nat} {body : Body} {id : ObjectId} {h t : Store}
    (run : Ends (install home k name strict n body) h id t) :
    retrieve id t.extra.methods = some ⟨home,k,strict,n,body⟩ ∧
    refer t home (ascii name) k = some id ∧ t.extra.names = h.extra.names ∧
    t.extra.events = h.extra.events := by
  rw [relation,runs_iff,install_eq] at run
  exact LiteralMethod.installed run

end JsProof.JSCert.Registered.LiteralPlan
