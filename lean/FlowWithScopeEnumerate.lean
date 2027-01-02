import FlowWithScopeClosure

/-!
Resolve the loop variable separately on every visit. Only a normal
resumption checks for a structural change. Break, return and throw may
leave the loop even when that check would have failed.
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

def visit (k : Stack) (loop : Loop) : List String → Task
  | [] => emit k .normal
  | x::rest =>
    resolve loop.name (fun ref =>
      store (str x) (enterStmt (.enumerating loop rest::k) loop.ctx loop.body)
        (some ref)) loop.ctx.scopes

theorem visit_eq (loop : Loop) (keys : List String) :
    outcome (visit k loop keys) s = enumerate s k loop keys := by
  cases keys with
  | nil => rfl
  | cons x xs =>
    rw [visit,resolve_eq,enumerate]
    cases s.resolve loop.name loop.ctx.scopes with
    | none => rfl
    | some => exact store_eq _ _ _

def startFor (k : Stack) (ctx : Context) (x y : String) (body : Stmt) :=
  object ctx y fun i => query (fun s => s.record i) fun
    | ⟨.ordinary,cells,version⟩ => visit k ⟨ctx,x,i,version,body⟩ (Cells.names cells)
    | _ => .blocked "non-ordinary enumeration"

theorem startFor_eq (x y : String) (b : Stmt) :
    outcome (startFor k ctx x y b) s = startLoop s k ctx x y b := by
  rw [startFor,object_eq,startLoop]
  cases s.object ctx y with
  | none => rfl
  | some i =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [query_eq]
    cases s.record i with
    | none => rfl
    | some r =>
      rcases r with ⟨role,cells,version⟩
      cases role <;> first | rfl | exact visit_eq _ _

def continueFor (k : Stack) (loop : Loop) (keys : List String) : Exit → Task
  | .broken => emit k .normal
  | .normal => query (fun s => s.record loop.obj) fun r =>
    Flow.Linear.insist (r.version == loop.version) (visit k loop keys)
  | e => emit k e

theorem continueFor_eq (loop : Loop) (keys : List String) (e : Exit) :
    outcome (continueFor k loop keys e) s = resumeLoop s k loop keys e := by
  cases e with
  | normal =>
    rw [continueFor,query_eq,resumeLoop]
    cases s.record loop.obj with
    | none => rfl
    | some r =>
      simp only [Option.bind_eq_bind,Option.bind_some,Flow.Linear.insist]
      cases r.version == loop.version with
      | false => rfl
      | true => exact visit_eq _ _
  | _ => rfl

theorem edited {loop : Loop} (record : s.record loop.obj = some frame)
    (changed : (frame.version == loop.version) = false) (keys : List String) :
    outcome (continueFor k loop keys .normal) s = none ∧
    outcome (continueFor k loop keys .broken) s = deliver s k .normal ∧
    outcome (continueFor k loop keys (.raised v)) s = deliver s k (.raised v) := by
  refine ⟨?_,rfl,rfl⟩
  rw [continueFor,query_eq,record]
  simp only [Option.bind_eq_bind,Option.bind_some,Flow.Linear.insist,changed]
  rfl

end JsProof.Test262.WithScopeComposition
