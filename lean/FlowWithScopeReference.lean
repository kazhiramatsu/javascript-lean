import FlowWithScopePlan

/-!
Search the active chain one frame at a time. Making a missing
assignment global happens at the write, after evaluation of the RHS.
Crossing an object environment never changes the current receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScopeComposition
open WithScope
open GeneratorMeta (V str flag)
open Objects (ObjectId)
open Flow.Linear (Code effect fetch)
variable {s t : World} {m n : Machine} {k : Stack} {ctx : Context}
  {i : ObjectId} {v : V} {x : String} {r : Reference} {frame : Record}

def resolve (x : String) (done : Reference → Task) : Chain → Task
  | [] => .read fun s => done ⟨x,if (s.field 0 x).isSome then some 0 else none⟩
  | i::rest => query (fun s => s.record i) fun record =>
    if (Cells.find record.cells x).isSome then done ⟨x,some i⟩
    else resolve x done rest

theorem resolve_eq (x : String) (k : Reference → Task) (chain : Chain) :
    outcome (resolve x k chain) s = (s.resolve x chain >>= fun r => outcome (k r) s) := by
  induction chain with
  | nil => rfl
  | cons i rest ih =>
    rw [resolve,query_eq,World.resolve]
    cases p : s.record i with
    | none => rfl
    | some r =>
      cases e : (Cells.find r.cells x).isSome
      · simp only [Option.bind_eq_bind,Option.bind_some, e, Bool.false_eq_true, ite_false]
        exact ih
      · simp only [Option.bind_eq_bind,Option.bind_some, e, ite_true]
        rfl

def sink (ctx : Context) (done : Option Reference → Task) : Sink → Task
  | .discard => done none
  | .initialize x | .store (.name x) => resolve x (fun r => done (some r)) ctx.scopes
  | .store (.self x) => done (some ⟨x,some ctx.receiver⟩)

theorem sink_eq (ctx : Context) (done : Option Reference → Task) (whereTo : Sink) :
    outcome (sink ctx done whereTo) s = (s.target ctx whereTo >>= fun ref => outcome (done ref) s) := by
  cases whereTo with
  | discard => rfl
  | «initialize» x =>
    rw [sink,resolve_eq,World.target]
    cases s.resolve x ctx.scopes <;> rfl
  | store c =>
    cases c with
    | self => rfl
    | name x =>
      rw [sink,resolve_eq,World.target,World.place]
      cases s.resolve x ctx.scopes <;> rfl

def store (v : V) (done : Task) : Option Reference → Task
  | none => done
  | some ref => put (fun s => s.write (ref.owner.getD 0) ref.name v) done

theorem store_eq (v : V) (done : Task) (ref : Option Reference) :
    outcome (store v done ref) s = (s.store v ref >>= fun t => outcome done t) := by
  cases ref with
  | none => rfl
  | some => exact put_eq _ _

theorem global (v : V) (done : Task) (external : builtin x = none) :
    outcome (store v done (some ⟨x,none⟩)) s =
      outcome done {s with global := Cells.put s.global x v} := by
  rw [store_eq,absent_creates_global v external]; rfl

theorem shadow {cell : Cell} (hit : s.record i = some frame)
    (found : Cells.find frame.cells x = some cell) (done : Option Reference → Task) :
    outcome (sink {ctx with scopes := i::ctx.scopes} done (.initialize x)) s =
      outcome (done (some ⟨x,some i⟩)) s := by
  rw [sink_eq,var_initializer hit found]; rfl

theorem receiver (done : Option Reference → Task) :
    outcome (sink {ctx with scopes := i::ctx.scopes} done (.store (.self x))) s =
      outcome (done (some ⟨x,some ctx.receiver⟩)) s := rfl

end JsProof.Test262.WithScopeComposition
