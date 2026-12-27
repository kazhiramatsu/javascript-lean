import ObjectCompoundBinary

/-!
Pre- and post-updates, ECMA-262 (2025) §13.4. Resolve once, read,
ToNumeric, add or subtract one in the *converted* kind, PutValue on
the same reference, then select the expression result. The arithmetic
parameter supplies binary64 addition. No BigInt conversion to Number
takes place. Abrupt completion retains the state of the failed action.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Update
open Values

open Compound (Arithmetic chain Flow chain_iff)

inductive Direction where
  | inc | dec
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Position where
  | before | after
  deriving Repr, DecidableEq, Lean.ToExpr

structure Operation where
  dir : Direction
  pos : Position
  deriving Repr, DecidableEq, Lean.ToExpr

def Direction.one : Direction → Number
  | .inc => Number.ofNat 1
  | .dec => (Number.ofNat 1).negate

def Direction.offset (i : Int) : Direction → Int
  | .inc => i + 1
  | .dec => i - 1

def Operation.returned (op : Operation) (old new : Value) : Value :=
  match op.pos with
  | .before => new
  | .after => old

abbrev Sum := Number → Number → Option Number

def adjust (sum : Sum) (d : Direction) : Value → Option Value
  | .primitive (.number n) => do return .primitive (.number (← sum n d.one))
  | .primitive (.big i) => some (.primitive (.big (d.offset i)))
  | _ => none

structure Actions (S L R : Type) where
  resolve : Heap S → Option (Outcome S L)
  read : Heap S → L → Option (Outcome S (R × Value))
  arithmetic : Arithmetic S
  sum : Sum
  write : Heap S → R → Value → Option (Outcome S Unit)

variable {S L R : Type}

def fromAssignment (a : Compound.Actions S L R) (arith : Arithmetic S) (sum : Sum) :
    Actions S L R := ⟨a.resolve,a.read,arith,sum,a.write⟩

variable (a : Actions S L R) (op : Operation)

/-- The non-addition conversion used in ApplyStringOrNumericBinaryOperator
is ToPrimitive(number) followed by primitive ToNumeric. -/
def toNumeric (h : Heap S) (v : Value) := Compound.convert a.arithmetic .sub h v

def commit (h : Heap S) (ref : R) (old : Value) : Option (Outcome S Value) := do
  let new ← adjust a.sum op.dir old
  chain (a.write h ref new) fun _ t => some (.normal (op.returned old new),t)

def run (h : Heap S) : Option (Outcome S Value) :=
  chain (a.resolve h) fun first t =>
    chain (a.read t first) fun pair u =>
      chain (toNumeric a u pair.2) fun old s => commit a op s pair.1 old

def Committed (h : Heap S) (ref : R) (old : Value) (out : Outcome S Value) : Prop :=
  ∃ new, adjust a.sum op.dir old = some new ∧
    Flow (a.write h ref new) (fun _ t result => (.normal (op.returned old new),t) = result) out

def Executes (h : Heap S) : Outcome S Value → Prop :=
  Flow (a.resolve h) fun first t =>
    Flow (a.read t first) fun pair u =>
      Flow (toNumeric a u pair.2) fun old s => Committed a op s pair.1 old

variable {a op} {h t u s w : Heap S} {first : L} {ref : R} {raw old new result : Value}
    {out other : Outcome S Value}

theorem commit_iff : commit a op s ref old = some out ↔ Committed a op s ref old out := by
  unfold commit
  constructor
  · intro ok
    cases hit : adjust a.sum op.dir old with
    | none => rw [hit] at ok; cases ok
    | some new =>
      rw [hit] at ok
      exact ⟨new,hit,(chain_iff fun _ _ _ => (Option.some.injEq _ _).to_iff).mp ok⟩
  · rintro ⟨new,adj,store⟩
    rw [adj]
    exact (chain_iff fun _ _ _ => (Option.some.injEq _ _).to_iff).mpr store

theorem run_iff : run a op h = some out ↔ Executes a op h out :=
  chain_iff fun _ _ _ => chain_iff fun _ _ _ => chain_iff fun _ _ _ => commit_iff

theorem Executes.unique (x : Executes a op h out) (y : Executes a op h other) : out = other :=
  Option.some.inj ((run_iff.mpr x).symm.trans (run_iff.mpr y))

theorem normal_iff :
    Executes a op h (.normal result,w) ↔
      ∃ first t ref raw u old s new,
        a.resolve h = some (.normal first,t) ∧
        a.read t first = some (.normal (ref,raw),u) ∧
        Compound.Converted a.arithmetic .sub u raw (.normal old,s) ∧
        adjust a.sum op.dir old = some new ∧
        a.write s ref new = some (.normal (),w) ∧
        op.returned old new = result := by
  constructor
  · intro ok
    cases ok with
    | normal resolved rest =>
      cases rest with
      | normal got next =>
        cases next with
        | normal conv committed =>
          obtain ⟨_,adj,flow⟩ := committed
          cases flow with
          | normal written selected =>
            cases selected
            exact ⟨_,_,_,_,_,_,_,_,resolved,got,Compound.convert_iff.mp conv,adj,written,rfl⟩
  · rintro ⟨first,t,r,v,u,old,s,new,resolved,got,conv,adj,write,rfl⟩
    exact .normal resolved (.normal got (.normal (Compound.convert_iff.mpr conv)
      ⟨new,adj,.normal write rfl⟩))

theorem read_failed (resolved : a.resolve h = some (.normal first,t))
    (got : a.read t first = some (.throwValue raw,u)) :
    run a op h = some (.throwValue raw,u) :=
  run_iff.mpr (.normal resolved (.thrown got))

theorem conversion_failed (resolved : a.resolve h = some (.normal first,t))
    (got : a.read t first = some (.normal (ref,raw),u))
    (err : toNumeric a u raw = some (.typeError,s)) :
    run a op h = some (.typeError,s) :=
  run_iff.mpr (.normal resolved (.normal got (.failed err)))

theorem write_failed (resolved : a.resolve h = some (.normal first,t))
    (got : a.read t first = some (.normal (ref,raw),u))
    (conv : toNumeric a u raw = some (.normal old,s))
    (adj : adjust a.sum op.dir old = some new)
    (err : a.write s ref new = some (.throwValue result,w)) :
    run a op h = some (.throwValue result,w) :=
  run_iff.mpr (.normal resolved (.normal got (.normal conv ⟨new,adj,.thrown err⟩)))

end JsProof.Objects.Update
