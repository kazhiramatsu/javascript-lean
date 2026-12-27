import ObjectStringForm

/-! Closed text expressions. Addition has two primitive String
operands, so ToPrimitive and ToString cannot invoke user code. Slice
and substring act on already evaluated number literals. Their normal
executions and the final form method preserve an arbitrary heap. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Composition
open Values (Text Number Datum)

abbrev Env := List (String × Text)

def lookup (env : Env) (name : String) :=
  (env.find? (fun x => x.1 == name)).map Prod.snd

structure Range where
  method : Segment
  first : Number
  last : Option Number
  deriving Repr, Lean.ToExpr

def number (n : Number) := Value.primitive (.number n)
def text (s : Text) := Value.primitive (.text s)

def Range.args (c : Range) : List Value :=
  number c.first :: match c.last with | none => [] | some v => [number v]

def Range.read (c : Range) (s : Text) :=
  c.method.answer s (ArraySearch.truncate c.first) (c.last.map ArraySearch.truncate)

def Range.events (c : Range) (s : Text) : List Event :=
  .text (text s) (.normal s) :: .number (number c.first) (.normal c.first) ::
    match c.last with | none => [] | some v => [.number (number v) (.normal v)]

def Range.Executes (c : Range) (s : Text) :=
  ∀ {S : Type} (ops : Ops S) (h : Heap S),
    Strings.Executes ops h ((Position.span c.method).plan (text s) c.args)
      ⟨.normal (.text (c.read s)),h,c.events s⟩

section
variable {s : Text}

theorem as_text (ok : Text.Representable s) {S : Type} (ops : Ops S) (h : Heap S) :
    toText ops h (text s) = some (.normal s,h) := by
  apply coerce_iff.mpr
  have valid := allowed_iff.mpr ok
  have rendered : ops.codec.asText (text s) = some (.normal s) := by
    change (if allowed s then some (Completion.normal s) else none) = _
    rw [ite_eq_left valid]
  exact .value (Conversion.Exotic.run_iff.mp rfl) rendered

theorem Range.exec (r : Range) (valid : Text.Representable s) : r.Executes s := by
  intro S ops h
  apply run_iff.mp
  obtain ⟨m,x,right⟩ := r
  cases right with
  | none =>
    exact (open_span_iff m (text s) (args:=[number x]) rfl).mpr
      ⟨rfl,s,h,x,as_text valid ops h,rfl,rfl,rfl⟩
  | some y =>
    exact (span_iff m (text s) (args:=[number x,number y]) (v:=number y) rfl).mpr
      ⟨rfl,s,h,x,h,y,as_text valid ops h,rfl,rfl,rfl,rfl⟩

theorem form_exec (m : Form) (valid : Text.Representable s) {S : Type}
    (ops : Ops S) (h : Heap S) :
    Executes ops h (m.plan (text s) [])
      ⟨.normal (m.answer s),h,[.text (text s) (.normal s)]⟩ :=
  run_iff.mp (Form.normal_iff.mpr
    ⟨rfl,s,as_text valid ops h,valid,Form.answer_iff.mp rfl,rfl⟩)

end

inductive Term where
  | literal (s : Text)
  | localText (name : String)
  | plus (left right : Term)
  | part (receiver : Term) (r : Range)
  deriving Repr, Lean.ToExpr

def Term.eval (env : Env) : Term → Option Text
  | .literal s => if allowed s then some s else none
  | .localText name => do
    let s ← lookup env name
    if allowed s then return s else none
  | .plus a b => do
    let s ← a.eval env
    let t ← b.eval env
    if s.length + t.length ≤ 9007199254740991 then return s ++ t else none
  | .part a r => r.read <$> a.eval env

inductive Evaluates (env : Env) : Term → Text → Prop where
  | literal : Text.Representable s → Evaluates env (.literal s) s
  | localText : lookup env name = some s → Text.Representable s → Evaluates env (.localText name) s
  | plus : Evaluates env a s → Evaluates env b t → s.length + t.length ≤ 9007199254740991 →
      Evaluates env (.plus a b) (s ++ t)
  | part : Evaluates env a s → r.Executes s → Evaluates env (.part a r) (r.read s)

variable {s : Text} {env : Env}

theorem Evaluates.representable (ok : Evaluates env a s) : Text.Representable s := by
  induction ok with
  | literal valid | localText _ valid => exact valid
  | plus _ _ size left right =>
    exact ⟨Text.valid_append.mpr ⟨left.1,right.1⟩,by rw [List.length_append];exact size⟩
  | part _ _ sub => exact Segment.representable _ sub _ _

theorem evaluates_iff : Term.eval env a = some s ↔ Evaluates env a s := by
  constructor
  · intro ok
    induction a generalizing s with
    | literal t =>
      rw [Term.eval] at ok
      split at ok
      next valid => cases ok;exact .literal (allowed_iff.mp valid)
      next => cases ok
    | localText name =>
      obtain ⟨u,found,rest⟩ := Assign.bind_some_iff.mp ok
      split at rest
      next valid => cases rest;exact .localText found (allowed_iff.mp valid)
      next => cases rest
    | plus a b left right =>
      obtain ⟨u,l,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨v,r,rest⟩ := Assign.bind_some_iff.mp rest
      split at rest
      next size => cases rest;exact .plus (left l) (right r) size
      next => cases rest
    | part a range ih =>
      obtain ⟨v,read,rfl⟩ := Assign.map_some ok
      exact .part (ih read) (range.exec (ih read).representable)
  · intro ok
    induction ok with
    | literal valid => rw [Term.eval,ite_eq_left (allowed_iff.mpr valid)]
    | localText found valid =>
      rw [Term.eval,found]
      dsimp only [Bind.bind,Option.bind]
      rw [ite_eq_left (allowed_iff.mpr valid)];rfl
    | plus _ _ size left right =>
      rw [Term.eval,left]
      dsimp only [Bind.bind,Option.bind]
      rw [right]
      dsimp only [Bind.bind,Option.bind]
      rw [ite_eq_left size];rfl
    | part _ _ ih => rw [Term.eval,ih];rfl

end JsProof.Objects.Strings.Composition
