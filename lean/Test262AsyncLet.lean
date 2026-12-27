import Test262BindingLex

/-!
ECMA-262 edition 16, §§12.10.1, 13.1.1, 14.5, 14.7.5, 15.6.
The statement after the for-await parenthesis must be a Statement.
In a sloppy Script, a bare let can be an identifier expression. A
following block or assignment starts a separate statement only after
ASI at a line boundary. The inserted semicolon ends an expression
statement outside the for head. The generator is declared but never
invoked. Its body is retained without evaluating the let reference.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncLet
open Destructuring.Read (take)

abbrev Tokens := Destructuring.Tokens
abbrev lexAll := Destructuring.lexAll

inductive Tail where
  | block
  | assignment (value : Nat)
  deriving Lean.ToExpr, DecidableEq

structure Program where
  following : Tail
  deriving Lean.ToExpr, DecidableEq

def head : Tokens → Option Tokens
  | ⟨.word "async",_⟩ :: ⟨.word "function",false⟩ :: ts =>
    take [.star,.word "f",.lp,.rp,.lc,.word "for",.word "await",.lp,.word "var",
      .word "x",.word "of",.lb,.rb,.rp,.word "let"] ts
  | _ => none

def following : Tokens → Option Program
  | [⟨.lc,true⟩,⟨.rc,_⟩,⟨.rc,_⟩] => some ⟨.block⟩
  | [⟨.word "x",true⟩,⟨.eq,_⟩,⟨.number v,_⟩,⟨.semi,_⟩,⟨.rc,_⟩] =>
    some ⟨.assignment v⟩
  | _ => none

def parse (strict : Bool) (ts : Tokens) : Option Program :=
  if strict then none else head ts >>= following

/-- Tokens at the insertion point, independently of the parser result. -/
inductive Boundary : Tokens → Tail → Prop where
  | block (a b : Bool) : Boundary [⟨.lc,true⟩,⟨.rc,a⟩,⟨.rc,b⟩] .block
  | assignment (v : Nat) (a b c d : Bool) :
    Boundary [⟨.word "x",true⟩,⟨.eq,a⟩,⟨.number v,b⟩,⟨.semi,c⟩,⟨.rc,d⟩] (.assignment v)

theorem Boundary.newline {ts : Tokens} {f : Tail} (h : Boundary ts f) :
    ∃ token rest, ts = ⟨token,true⟩ :: rest ∧ (token = .lc ∨ token = .word "x") := by
  cases h with
  | block => exact ⟨_,_,rfl,Or.inl rfl⟩
  | assignment => exact ⟨_,_,rfl,Or.inr rfl⟩

theorem following_iff {ts : Tokens} {p : Program} :
    following ts = some p ↔ Boundary ts p.following := by
  constructor
  · intro h
    unfold following at h
    split at h
    · cases h; exact .block _ _
    · cases h; exact .assignment _ _ _ _ _
    · cases h
  · intro h
    cases p with
    | mk f =>
      change Boundary ts f at h
      cases h <;> rfl

theorem parse_iff {strict : Bool} {ts : Tokens} {p : Program} :
    parse strict ts = some p ↔
      strict = false ∧ ∃ rest, head ts = some rest ∧ Boundary rest p.following := by
  constructor
  · intro h
    cases strict with
    | true => cases h
    | false =>
      refine ⟨rfl,?_⟩
      change (head ts >>= following) = some p at h
      cases front : head ts with
      | none => rw [front] at h; cases h
      | some rest =>
        rw [front] at h
        exact ⟨rest,rfl,following_iff.mp h⟩
  · rintro ⟨rfl,rest,front,boundary⟩
    change (head ts >>= following) = some p
    rw [front]
    exact following_iff.mpr boundary

/-- A reference to let is delayed in the loop body. The assignment
targets the hoisted local x in the generator function. -/
inductive Statement where
  | forAwaitEmptyReadLet
  | block
  | assignX (v : Nat)
  deriving DecidableEq

def Tail.statement : Tail → Statement
  | .block => .block
  | .assignment v => .assignX v

def Program.body (p : Program) : List Statement :=
  [.forAwaitEmptyReadLet,p.following.statement]

structure RealmState where
  binding : Option (List Statement) := none
  calls : Nat := 0
  jobs : Nat := 0
  reads : Nat := 0
  reports : Nat := 0

/-- The only top-level item is a hoistable declaration. -/
def instantiate (r : RealmState) (p : Program) : RealmState :=
  {r with binding := some p.body}

theorem instantiate_effects (r : RealmState) (p : Program) :
    (instantiate r p).binding = some [.forAwaitEmptyReadLet,p.following.statement] ∧
    (instantiate r p).calls = r.calls ∧ (instantiate r p).jobs = r.jobs ∧
    (instantiate r p).reads = r.reads ∧ (instantiate r p).reports = r.reports :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def Dormant (p : Program) (r : RealmState) : Prop :=
  r.binding = some p.body ∧ r.calls = 0 ∧ r.jobs = 0 ∧ r.reads = 0 ∧ r.reports = 0

instance (p : Program) (r : RealmState) : Decidable (Dormant p r) := by
  unfold Dormant
  infer_instance

def Program.check (p : Program) : Bool := decide (Dormant p (instantiate {} p))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse strict ts = some p ∧
    Dormant p (instantiate {} p)

theorem pass {src header body : String} {tokens : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok tokens) (parsed : parse false tokens = some p)
    (checked : p.check = true) :
    Pass false (script false src) :=
  ⟨tokens,p,lexedWith lexAll bind comment tokenized false,parsed,of_decide_eq_true checked⟩

theorem never_strict (source : String) : ¬ Pass true source := by
  rintro ⟨_,_,_,parsed,_⟩
  cases parsed

theorem Pass.effects {strict : Bool} {src : String} (ok : Pass strict src) :
    strict = false ∧ ∃ ts rest p, LexedWith lexAll strict src ts ∧ head ts = some rest ∧
      Boundary rest p.following ∧ Dormant p (instantiate {} p) := by
  obtain ⟨ts,p,lex,parsed,still⟩ := ok
  obtain ⟨mode,tail,front,boundary⟩ := parse_iff.mp parsed
  exact ⟨mode,ts,tail,p,lex,front,boundary,still⟩

end JsProof.Test262.AsyncLet
