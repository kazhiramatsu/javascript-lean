import FlowBlockBindingsCells
import FlowGeneratorMetaCreate

/-!
The projected function object has identity and callability. Declaration
instantiation captures a chain of addresses. The call reinstates that
chain but reads the current versions. Only sloppy publication skips the
inner binding and assigns through the surrounding lexical chain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BlockBindingsComposition
open Flow.Linear
open GeneratorMeta (V)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store)
open BlockBindings (State Cmd Op Exit Binder Literal restore)
open EvalLexical (select)
variable {s t u : State} {cmd : Cmd} {op : Op} {c : Exit} {x : String} {v : V}
  {p : BlockBindings.Program} {strict : Bool}

open GeneratorMeta (fn functionProto)
def allocate : Code State Unit :=
  .read fun s => (isolate s.env.realm.functions
    (GeneratorMetaComposition.fresh .ordinary (fn functionProto "f" 0))).bind fun pair =>
      (init "f" (.object pair.1)).bind fun _ => modify fun t =>
        {t with
          env := {t.env with realm := {s.env.realm with functions := pair.2}}
          nested := some ⟨pair.1,s.env.active⟩}

theorem allocate_eq (s : State) : store allocate s = s.saveFunction := by
  rw [allocate,store_read,store_bind,isolate_eq,GeneratorMetaComposition.fresh_eq,State.saveFunction]
  cases s.env.realm.functions.fresh .ordinary (fn functionProto "f" 0) with
  | mk i w =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [store_then,init_eq];rfl

theorem fresh (created : Trace allocate s () t) :
    ∃ i, t.nested = some ⟨i,s.env.active⟩ ∧
      s.env.realm.functions.heap.node i = none ∧
      t.env.realm.functions.heap.node i = some (fn functionProto "f" 0) ∧
      t.env.realm.functions.role i = .ordinary ∧ t.env.active = s.env.active :=
  BlockBindings.saved ((allocate_eq _).symm.trans (store_trace.mp created))

def capture : Code State Unit :=
  .read fun s => fetch s.nested fun k => (load "f").bind fun actual =>
    require (actual = .object k.id) (.write {s with
      env := {s.env with active := k.captured}
      log := .entered k.id :: s.log} (.done ()))

theorem capture_eq (s : State) : store capture s = s.capture := by
  rw [capture,store_read,State.capture]
  apply store_lookup
  intro k
  rw [store_bind,load_eq]
  cases s.load "f" with
  | none => rfl
  | some value =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [store_require];rfl

theorem entered (ok : Trace capture s () t) :
    ∃ k, s.nested = some k ∧ s.load "f" = some (.object k.id) ∧
      t.env.active = k.captured ∧ t.env.memory = s.env.memory ∧ t.env.next = s.env.next ∧
      t.log = .entered k.id :: s.log :=
  BlockBindings.captured ((capture_eq _).symm.trans (store_trace.mp ok))

def publish : Code State Unit :=
  .read fun s => fetch s.nested fun k => (load "f").bind fun actual =>
    require (actual = .object k.id) (if s.strict then .done () else
      fetch (BlockBindings.behind s.env.active) fun outside =>
        .write {s with env := {s.env with active := outside}}
          ((assign "f" actual).bind fun _ => modify (restore s)))

theorem publish_eq (s : State) : store publish s = s.copy := by
  rw [publish,store_read,State.copy]
  apply store_lookup
  intro k
  rw [store_bind,load_eq]
  cases s.load "f" with
  | none => rfl
  | some value =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [store_require]
    cases (guard (value = .object k.id) : Option Unit) with
    | none => rfl
    | some _ =>
      dsimp only [Bind.bind,Option.bind]
      cases s.strict with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        rw [store_fetch]
        cases BlockBindings.behind s.env.active with
        | none => rfl
        | some outside =>
          dsimp only [Bind.bind,Option.bind]
          rw [store_write,store_then,assign_eq];rfl

theorem strict_copy (ok : Trace publish s () t) (mode : s.strict = true) : t = s :=
  BlockBindings.strict_copy ((publish_eq _).symm.trans (store_trace.mp ok)) mode

theorem sloppy (ok : Trace publish s () t) (mode : s.strict = false) :
    ∃ k outside u, s.nested = some k ∧ BlockBindings.behind s.env.active = some outside ∧
      Trace (assign "f" (.object k.id)) {s with env := {s.env with active := outside}} () u ∧
      t = restore s u := by
  obtain ⟨k,outside,u,found,place,write,rfl⟩ :=
    BlockBindings.sloppy_copy ((publish_eq _).symm.trans (store_trace.mp ok)) mode
  exact ⟨k,outside,u,found,place,store_trace.mpr ((assign_eq ..).trans write),rfl⟩

end JsProof.Test262.BlockBindingsComposition
