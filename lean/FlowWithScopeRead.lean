import FlowWithScopeReference

/-!
Preserve unresolved references. Reading through a reference requires
an owner. Method calls additionally recover the base object from the
same reference. Object literals retain their lexical closure captures.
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

def read (ctx : Context) (x : String) (done : V → Task) : Task :=
  resolve x (fun ref => fetch ref.owner fun i => query (fun s => s.field i x) done) ctx.scopes

theorem read_eqv (ctx : Context) (x : String) (done : V → Task) :
    outcome (read ctx x done) s = (s.read ctx x >>= fun a => outcome (done a) s) := by
  rw [read,resolve_eq,World.read]
  cases s.resolve x ctx.scopes with
  | none => rfl
  | some r =>
    cases r with
    | mk name owner => cases owner <;> first | rfl | exact query_eq _ _

def object (ctx : Context) (x : String) (done : ObjectId → Task) : Task :=
  read ctx x fun
    | .object i => done i
    | _ => .blocked "object required"

theorem object_eq (ctx : Context) (x : String) (done : ObjectId → Task) :
    outcome (object ctx x done) s = (s.object ctx x >>= fun i => outcome (done i) s) := by
  rw [object,read_eqv,World.object]
  cases s.read ctx x with
  | none => rfl
  | some a => cases a <;> rfl

def atom (ctx : Context) (done : V → Task) : Atom → Task
  | .literal v => done v
  | .name x => read ctx x done
  | .field x key => object ctx x fun i => query (fun s => s.member i key) done
  | .self key => query (fun s => s.member ctx.receiver key) done

theorem atom_eq (ctx : Context) (done : V → Task) (arg : Atom) :
    outcome (atom ctx done arg) s = (s.atom ctx arg >>= fun v => outcome (done v) s) := by
  cases arg with
  | literal => rfl
  | name => exact read_eqv _ _ _
  | self => exact query_eq _ _
  | field x key =>
    rw [atom,object_eq,World.atom]
    cases s.object ctx x with
    | none => rfl
    | some => exact query_eq _ _

def condition (ctx : Context) (test : Condition) (done : Bool → V → V → Task) : Task :=
  atom ctx (fun left => atom ctx
    (fun right => done (strictEqual left right == test.equal) left right) test.right) test.left

theorem condition_eq (ctx : Context) (test : Condition) (done : Bool → V → V → Task) :
    outcome (condition ctx test done) s =
      (test.run s ctx >>= fun (result,a,b) => outcome (done result a b) s) := by
  rw [condition,atom_eq,Condition.run]
  cases s.atom ctx test.left with
  | none => rfl
  | some a =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [atom_eq]
    cases s.atom ctx test.right <;> rfl

end JsProof.Test262.WithScopeComposition
