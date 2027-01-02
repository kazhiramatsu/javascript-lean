import FlowTryLoopCells

/-!
Only the chosen comparison branch runs. The comparison increments
the observation count after both operands have been read. Unsupported
operands block, and raising a harness error permanently increments the
failure monitor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryLoopComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open TryFlowComposition (Block Implements)
open TryLoop (Loop Next carry discharge)
open TryLoop (Store Scope Slot Simple Stmt Comparison)
variable {s t : Store} {scope : Scope} {v : Atom} {r : TryFlow.Result Atom}
  {key : Slot} {op : TryLoop.Op} {z : Int} {p : Stmt}

def failure : Block Store Atom :=
  .read fun s => .write {s with failed := s.failed+1} (.done (.thrown .failure))

def simple (scope : Scope) : Simple → Block Store Atom
  | .empty => .done (.normal none)
  | .fail => failure
  | .message ref => (load scope ref).bind fun
    | .integer _ | .text _ => failure
    | _ => .blocked "unsupported failure message"
  | .unbound => .done (.thrown .reference)
  | .raise argument => (operand scope argument).bind fun payload => .done (.thrown payload)
  | .declare k n => insist (TryLoop.fits n) <| (put k (.integer n)).bind fun _ => .done (.normal none)
  | .update k op n => assign k op n
  | .stop => .done (.stop none none)
  | .next => .done (.next none none)

theorem simple_eq (scope a s) : effect (simple scope a) s = TryLoop.simple a scope s := by
  cases a with
  | empty | fail | unbound | stop | next => rfl
  | message ref =>
    rw [simple,sequence,load_eq,TryLoop.simple]
    cases ref.read scope s with
    | none => rfl
    | some v => cases v <;> rfl
  | raise e =>
    rw [simple,sequence,operand_eq,TryLoop.simple]
    cases e.evaluate scope s <;> rfl
  | declare k z => rw [simple,test,TryLoop.simple]; rfl
  | update k op z => exact assign_eq k op z s

abbrev Statement := Scope → Block Store Atom

def branch (ref : TryLoop.Ref) (op : Comparison) (v : Atom) (yes : Statement) : Statement :=
  fun scope => (load scope ref).bind fun x =>
    fetch (TryLoop.compare x v op) fun b =>
      .read fun t => .write {t with compared := t.compared+1}
        (if b then (yes scope).bind fun q => .done (q.fill .undef)
         else .done (.normal (some .undef)))

def Represents (x : Statement) (a : TryLoop.Code) : Prop := ∀ scope, Implements (x scope) (a scope)

theorem branch_eq {x a} (h : Represents x a) (ref op v scope s) :
    effect (branch ref op v x scope) s = TryLoop.branch ref op v a scope s := by
  rw [branch,sequence,load_eq,TryLoop.branch]
  cases ref.read scope s with
  | none => rfl
  | some left =>
    dsimp only [Bind.bind,Option.bind,Option.map]
    apply lookup_eq
    intro b
    cases b with
    | false => rfl
    | true =>
      rw [effect,effect,ite_eq_left (rfl : true = true),ite_eq_left (rfl : true = true),
        sequence,h scope]
      rfl

def follow (x y : Statement) : Statement :=
  fun scope => TryFlowComposition.follow (x scope) (y scope)

theorem follow_eq {x y a b} (hx : Represents x a) (hy : Represents y b) (scope s) :
    effect (follow x y scope) s = TryLoop.sequence a b scope s := by
  rw [follow,TryFlowComposition.follow_eq (hx scope) (hy scope),
    TryFlowComposition.append,TryLoop.sequence]
  apply continue_eq
  rintro ⟨result,t⟩
  cases result with
  | normal slot => cases slot <;> rfl
  | _ => rfl

end JsProof.Test262.TryLoopComposition
