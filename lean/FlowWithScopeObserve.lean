import FlowWithScopeResume

/-!
A successful observation records exactly the checked operands.
A missing property and a nonmatching value block different plans.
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

def enter (k : Stack) (ctx : Context) (x : String) (b : Stmt) : Task :=
  object ctx x fun i =>
    query (fun s => s.ordinary i) fun _ =>
      modify (fun s => s.event (.enter i)) (enterStmt k {ctx with scopes := i::ctx.scopes} b)

theorem enter_scope (x : String) (b : Stmt) :
    outcome (enter k ctx x b) s = WithScope.enter s k ctx x b := by
  rw [enter,object_eq,WithScope.enter]
  cases s.object ctx x with
  | none => rfl
  | some i =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [query_eq]
    cases s.ordinary i <;> rfl

def verify (k : Stack) (ctx : Context) (a b : Atom) :=
  atom ctx (fun u => atom ctx (fun v =>
    Flow.Linear.insist (decide (u = v))
      (modify (fun s => s.event (.check u v false true)) (emit k .normal))) b) a

theorem verify_eq (a b : Atom) :
    outcome (verify k ctx a b) s = WithScope.same s k ctx a b := by
  rw [verify,atom_eq,WithScope.same]
  cases s.atom ctx a with
  | none => rfl
  | some u =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [atom_eq]
    cases s.atom ctx b with
    | none => rfl
    | some v =>
      simp only [Option.bind_eq_bind,Option.bind_some,Flow.Linear.insist]
      cases decide (u = v) <;> rfl

def observe (k : Stack) (ctx : Context) (test : Condition) :=
  condition ctx test fun failed a b =>
    if failed then .blocked "assertion failed"
    else modify (fun s => s.event (.check a b true (!test.equal))) (emit k .normal)

theorem observe_eq (test : Condition) :
    outcome (observe k ctx test) s = WithScope.observe s k ctx test := by
  rw [observe,condition_eq,WithScope.observe]
  cases test.run s ctx with
  | none => rfl
  | some result => rcases result with ⟨(_|_),_,_⟩ <;> rfl

def unbound (k : Stack) (ctx : Context) (x : String) :=
  resolve x (fun r => Flow.Linear.insist r.owner.isNone
    (modify (fun s => s.event (.missing x)) (emit k .normal))) ctx.scopes

theorem unbound_eq (x : String) : outcome (unbound k ctx x) s = WithScope.probe s k ctx x := by
  rw [unbound,resolve_eq,WithScope.probe]
  cases s.resolve x ctx.scopes with
  | none => rfl
  | some ref => rcases ref with ⟨_,_|_⟩ <;> rfl

end JsProof.Test262.WithScopeComposition
