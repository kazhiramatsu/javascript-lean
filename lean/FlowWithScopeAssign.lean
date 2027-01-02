import FlowWithScopeRead

/-!
Deleting a property during the evaluation of the RHS cannot move
the reference captured on the left. A skipped deletion leaves the
object version unchanged. A non-configurable property reports false.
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

def remove (x : String) (done : V → Task) (ref : Reference) : Task :=
  match ref.owner with
  | none => modify (fun s => s.event (.remove none x true)) (done (flag true))
  | some i => query (fun s => s.record i) fun r =>
    fetch (Cells.find r.cells x) fun c =>
    if !c.configurable then
      modify (fun s => s.event (.remove (some i) x false)) (done (flag false))
    else
      let next := {r with cells := Cells.erase r.cells x, version := r.version+1}
      modify (fun s => (s.replace i next).event (.remove (some i) x true)) (done (flag true))

theorem remove_eq (ctx : Context) (x : String) (done : V → Task) :
    outcome (resolve x (remove x done) ctx.scopes) s =
      (s.delete ctx x >>= fun (v,t) => outcome (done v) t) := by
  rw [resolve_eq,World.delete]
  cases s.resolve x ctx.scopes with
  | none => rfl
  | some ref =>
    rcases ref with ⟨_,_|i⟩
    · rfl
    dsimp only [Option.bind_eq_bind,Option.bind_some,remove]
    rw [query_eq]
    cases s.record i with
    | none => rfl
    | some r =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [fetch_eq]
      cases Cells.find r.cells x with
      | none => rfl
      | some c =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases c.configurable <;> rfl

def rhs (ctx : Context) (done : V → Task) : Right → Task
  | .atom a => atom ctx done a
  | .remove x => resolve x (remove x done) ctx.scopes
  | .literal fields => .read fun s =>
    let (cells,t) := World.entries ctx s [] fields
    let (id,u) := t.fresh ⟨.ordinary,cells,0⟩
    .write u (done (.object id))

theorem rhs_eq (ctx : Context) (done : V → Task) (value : Right) :
    outcome (rhs ctx done value) s =
      (s.evaluate ctx value >>= fun (v,t) => outcome (done v) t) := by
  cases value with
  | atom arg =>
    rw [rhs,atom_eq,World.evaluate]
    cases s.atom ctx arg <;> rfl
  | remove => exact remove_eq _ _ _
  | literal => rfl

def assign (k : Stack) (ctx : Context) (dest : Sink) (value : Right) :=
  sink ctx (fun ref => rhs ctx (fun v => store v (emit k .normal) ref) value) dest

theorem assign_eq (dest : Sink) (value : Right) :
    outcome (assign k ctx dest value) s = WithScope.assign s k ctx dest value := by
  rw [assign,sink_eq,WithScope.assign]
  cases s.target ctx dest with
  | none => rfl
  | some ref =>
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [rhs_eq]
    cases s.evaluate ctx value with
    | none => rfl
    | some r =>
      rcases r with ⟨a,t⟩
      exact store_eq _ _ _

end JsProof.Test262.WithScopeComposition
