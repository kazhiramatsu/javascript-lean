import FlowWithScopeCall

/-!
A closure captures the scope chain by identity. For a named immediate
function, add its immutable name in its own record before creating the
closure. The reference used to save the result belongs to the caller.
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

def closure (k : Stack) (ctx : Context) (dest : Sink) (b : Stmt) :=
  sink ctx (fun ref => .read fun s =>
    let (i,t) := s.close ctx.scopes b
    .write t (store (.object i) (emit k .normal) ref)) dest

theorem closure_eq (dest : Sink) (b : Stmt) :
    outcome (closure k ctx dest b) s = WithScope.dispatch s k ctx (.closure dest b) := by
  rw [closure,sink_eq,dispatch]
  cases s.target ctx dest with
  | none => rfl
  | some ref =>
    exact store_eq (s := (s.close ctx.scopes b).2) (.object (s.close ctx.scopes b).1)
      (emit k .normal) ref

def now (k : Stack) (ctx : Context) (dest : Option Reference)
    (label : Option String) (b : Stmt) : Task :=
  .read fun s =>
    let initial := match label with
      | none => s.close ctx.scopes b
      | some x =>
        let (i,t) := s.fresh {role := .selfName,cells := [⟨x,.object (s.next+1),false⟩]}
        t.close (i::ctx.scopes) b
    .write initial.2 (activate k dest initial.1 0 false)

theorem now_eq (dest : Option Reference) (label : Option String) (b : Stmt) :
    outcome (now k ctx dest label b) s =
      WithScope.activate (immediate s ctx label b).2 k dest
        (immediate s ctx label b).1 0 false := by
  rw [now,read_eq,write_eq,activate_eq]
  cases label <;> rfl

def eager (k : Stack) (ctx : Context) (dest : Sink) (label : Option String) (b : Stmt) :=
  sink ctx (fun ref => now k ctx ref label b) dest

theorem eager_eq (dest : Sink) (label : Option String) (b : Stmt) :
    outcome (eager k ctx dest label b) s = WithScope.dispatch s k ctx (.eager dest label b) := by
  rw [eager,sink_eq,dispatch]
  cases s.target ctx dest with
  | none => rfl
  | some => exact now_eq _ _ _

def hoisted (done : Task) : List (String × Stmt) → Task
  | [] => done
  | (x,b)::more => .read fun s =>
    let (id,t) := s.close [] b
    .write t (put (fun u => u.write 0 x (.object id)) (hoisted done more))

theorem hoisted_eq (done : Task) (fs : List (String × Stmt)) :
    outcome (hoisted done fs) s = (hoist s fs >>= fun u => outcome done u) := by
  induction fs generalizing s with
  | nil => rfl
  | cons pair more ih =>
    rcases pair with ⟨x,b⟩
    rw [hoisted,hoist,read_eq,write_eq,put_eq]
    cases s.close [] b with
    | mk i t =>
      dsimp only
      cases t.write 0 x (.object i) with
      | none => rfl
      | some => exact ih

end JsProof.Test262.WithScopeComposition
