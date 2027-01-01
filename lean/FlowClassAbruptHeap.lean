import FlowClassAbruptMachine

/-! Build the optional binding in source order before the assertions.
    A function-valued property allocates a closure without executing it. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.KeyAbruptFlow
open Values Objects KeyAbrupt
open Flow (Runs)
open Flow.Effect (Implements)

variable {s t : Scope} {h u : Store} {v : JSVal}

def allocate (o : Object) : Task ObjectId :=
  .read fun h =>
    let (id,after) := h.allocate o
    .write after (.done id)

theorem allocate_bind {o : Object} {α : Type} {k : ObjectId → Task α} {out : α} :
    Runs machine ((allocate o).bind k) h out u ↔
      Runs machine (k (h.allocate o).1) (h.allocate o).2 out u := by
  rw [allocate,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,rest⟩
    rw [Runs.read_iff,Runs.write_iff] at first
    cases first
    exact rest
  · exact fun more => ⟨_,_,.read (.write .done),more⟩

def materialize (scope : Scope) : KeyAbrupt.Member → Task (JSVal × Scope)
  | .undef => .done (.undef,scope)
  | .null => .done (.primitive .null,scope)
  | .number n => .done (number n,scope)
  | .object => (allocate plain).bind fun id => .done (.object id,scope)
  | .function b => (allocate {}).bind fun id => .done (.object id,scope.closed id b)

theorem materialize_iff {m : KeyAbrupt.Member} :
    Runs machine (materialize s m) h (v,t) u ↔ KeyAbrupt.materialize s h m = (v,t,u) := by
  cases m <;> rw [materialize]
  all_goals
    try rw [allocate_bind]
    exact ⟨fun ran => by cases ran; rfl,fun eq => by cases eq; exact .done⟩

def install (scope : Scope) (o : Object) : List (Method × KeyAbrupt.Member) → Task (Object × Scope)
  | [] => .done (o,scope)
  | (k,m)::xs =>
    (materialize scope m).bind fun (v,next) =>
      install next (o.put k.key (.fresh v)) xs

theorem install_iff {o final : Object} {xs : List (Method × KeyAbrupt.Member)} :
    Runs machine (install s o xs) h (final,t) u ↔ KeyAbrupt.install s h o xs = (final,t,u) := by
  induction xs generalizing s h o with
  | nil => exact ⟨fun ran => by cases ran; rfl,fun eq => by cases eq; exact .done⟩
  | cons m xs ih =>
    obtain ⟨key,m⟩ := m
    rw [install,Runs.bind_iff,KeyAbrupt.install]
    constructor
    · rintro ⟨⟨_,_⟩,_,made,rest⟩
      rw [materialize_iff.mp made]
      exact ih.mp rest
    · rcases eq : KeyAbrupt.materialize s h m with ⟨v,scope,heap⟩
      exact fun rest => ⟨(v,scope),heap,materialize_iff.mpr eq,ih.mpr rest⟩

def prepare : Option KeyAbrupt.Binding → Task Scope
  | none => .done start.1
  | some (.variable name b) =>
    (materialize start.1 (.function b)).bind fun (v,s) => .done {s with global := some (name,v)}
  | some (.object name nullProto entries) =>
    (install start.1 (if nullProto then {} else plain) entries).bind fun (obj,s) =>
    (allocate obj).bind fun id => .done {s with global := some (name,.object id)}

theorem prepare_iff {b : Option KeyAbrupt.Binding} :
    Runs machine (prepare b) start.2 s u ↔ KeyAbrupt.prepare b = (s,u) := by
  cases b with
  | none => exact ⟨fun ran => by cases ran; rfl,fun eq => by cases eq; exact .done⟩
  | some b =>
    cases b with
    | «variable» name code =>
      rw [prepare,Runs.bind_iff]
      constructor
      · rintro ⟨⟨_,_⟩,_,made,last⟩
        cases last
        rw [KeyAbrupt.prepare,materialize_iff.mp made]
      · intro eq; cases eq
        exact ⟨_,_,materialize_iff.mpr rfl,.done⟩
    | object name nullProto entries =>
      rw [prepare,Runs.bind_iff,KeyAbrupt.prepare]
      constructor
      · rintro ⟨⟨_,_⟩,_,made,last⟩
        rw [install_iff.mp made]
        rw [allocate_bind] at last
        cases last; rfl
      · rcases eq : KeyAbrupt.install start.1 start.2 (if nullProto then {} else plain) entries
          with ⟨obj,scope,heap⟩
        intro ok
        cases ok
        exact ⟨(obj,scope),heap,install_iff.mpr eq,allocate_bind.mpr .done⟩

end JsProof.Test262.Classes.KeyAbruptFlow
