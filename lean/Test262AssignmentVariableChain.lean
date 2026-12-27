import Test262AssignmentVariableRealm

/-!
An assignment chain resolves outermost first and writes innermost
first. Every assignment in a normal chain returns the value produced
by the final expression. No target is re-resolved after evaluation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentVariable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open Objects.Compound.Env (Record Context Resolves resolve_iff)
open Objects.Compound.Property (Expression)
open CompoundAccess (constant)
open JsProof.Test262.Runtime (Lexeme)

def binding (strict : Bool) (x : String) (rhs : Expression State) :=
  Objects.Assignment.Env.actions (ctx strict x) global scope (fun h _ => rhs h)

def member (strict : Bool) (x : String) (k : V) (rhs : Expression State) :=
  Objects.Assignment.Property.actions CompoundAccess.plain strict
    (receiver strict x) (constant k) rhs

def Target.assign (strict : Bool) (rhs : Expression State) : Target → Expression State
  | .binding x => Objects.Assignment.run (AssignmentVariable.binding strict x rhs)
  | .member x k => Objects.Assignment.run (AssignmentVariable.member strict x k rhs)

def chain (strict : Bool) (value : Atom) : List Target → Expression State
  | [] => value.get strict
  | target::rest => target.assign strict (chain strict value rest)

def Expr.run (strict : Bool) (e : Expr) := chain strict e.value e.targets

inductive Link (strict : Bool) : Target → World → World → World → V → World → Prop where
  | binding :
    Resolves (ctx strict x) h scope (.normal ref,t) →
    Objects.Assignment.Env.write (ctx strict x) global u ref v = some (.normal (),w) →
    Link strict (.binding x) h t u v w
  | member :
    receiver strict x h = some (.normal base,t) →
    Objects.Assignment.Property.Written CompoundAccess.plain strict u (base,k) v (.normal (),w) →
    Link strict (.member x k) h t u v w

inductive Chain (strict : Bool) (a : Atom) : List Target → World → V → World → Prop where
  | endValue : a.get strict h = some (.normal v,t) → Chain strict a [] h v t
  | assign : Link strict p h start last v t → Chain strict a tail start v last →
      Chain strict a (p::tail) h v t

def Expr.Evaluated (strict : Bool) (h : World) (v : V) (t : World) (e : Expr) :=
  Chain strict e.value e.targets h v t

variable {strict : Bool} {target : Target} {rhs : Expression State}
  {h t u w : World} {v : V} {a : Atom} {targets : List Target} {e : Expr}

theorem link_iff :
    target.assign strict rhs h = some (.normal v,w) ↔
    ∃ t u, Link strict target h t u v w ∧ rhs t = some (.normal v,u) := by
  cases target with
  | binding x =>
    rw [Target.assign,Objects.Assignment.run_iff,Objects.Assignment.normal_iff]
    constructor
    · rintro ⟨_,_,_,ref,right,put⟩
      exact ⟨_,_,.binding (resolve_iff.mp ref) put,right⟩
    · rintro ⟨_,_,link,right⟩
      cases link with
      | binding ref put => exact ⟨_,_,_,resolve_iff.mpr ref,right,put⟩
  | member x k =>
    rw [Target.assign,Objects.Assignment.run_iff,member,Objects.Assignment.Property.success]
    constructor
    · rintro ⟨_,_,_,_,_,base,index,right,put⟩
      cases index
      exact ⟨_,_,.member base put,right⟩
    · rintro ⟨_,_,link,right⟩
      cases link with
      | member base put => exact ⟨_,_,_,_,_,base,rfl,right,put⟩

theorem chain_iff :
    chain strict a targets h = some (.normal v,t) ↔ Chain strict a targets h v t := by
  induction targets generalizing h t with
  | nil =>
    constructor
    · exact Chain.endValue
    · intro ok;cases ok with | endValue hit => exact hit
  | cons p rest ih =>
    rw [chain,link_iff]
    constructor
    · rintro ⟨_,_,link,next⟩
      exact .assign link (ih.mp next)
    · intro ok
      cases ok with
      | assign link next => exact ⟨_,_,link,ih.mpr next⟩

theorem eval_iff : e.run strict h = some (.normal v,t) ↔ e.Evaluated strict h v t := chain_iff

theorem Chain.source (done : Chain strict a targets h v t) :
    ∃ start last, a.get strict start = some (.normal v,last) := by
  induction done with
  | endValue hit => exact ⟨_,_,hit⟩
  | assign _ _ inner => exact inner

theorem Chain.literal {literal : V} (done : Chain strict (.literal literal) targets h v t) :
    v = literal := by
  obtain ⟨_,_,hit⟩ := done.source
  cases hit; rfl
end JsProof.Test262.AssignmentVariable
