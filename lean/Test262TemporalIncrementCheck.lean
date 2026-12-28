import Test262TemporalIncrementRead

/-!
Check the actual method and the prefix of its complete option order before considering the result. For Duration.round, relativeTo must be a constructed ISO PlainDate or missing. All other options after roundingIncrement remain unread.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIncrement
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalOptions (Clean fieldKey)
open Values (Number Text)

open Objects.Temporal.Options (Kind Field Step)

def Program.site (p : Program) : Site := ⟨p.first.input.family, p.op⟩

def Program.kind (p : Program) : Options.Kind :=
  if p.op = .round then .round else .difference

def Program.auxiliary (p : Program) : Bool :=
  if p.kind = .difference then TemporalInvalid.initialized p.site.family p.second
  else p.second.isNone && p.receiverFirst

def Program.permits (p : Program) : Bool :=
  match p.layout with
  | .direct => decide (p.kind = .difference)
  | .smallest _ => decide (p.kind = .round)
  | .spread _ input =>
    decide (p.kind = .round ∧ p.site.family = .duration) &&
    TemporalInvalid.appropriate .date input

/-- Every property read up to and including the first invalid option. -/
def Program.reads (p : Program) : List Options.Field :=
  if p.kind = .difference then [.largestUnit,.roundingIncrement]
  else if p.site.family = .duration then [.largestUnit,.relativeTo,.roundingIncrement]
  else [.roundingIncrement]

def Program.rest (p : Program) : List Options.Step :=
  ((Options.readOrder p.kind p.site.family).getD []).drop p.reads.length

def check (p : Program) : Bool :=
  p.site.target.admitted && p.site.op.proto &&
  decide (TemporalOptions.method p.op = some p.kind) &&
  decide (Options.readOrder p.kind p.site.family = some (p.reads.map Options.Step.get ++ p.rest)) &&
  p.permits && TemporalInvalid.appropriate p.site.family p.first.input &&
  p.auxiliary && !p.arguments.isEmpty && p.arguments.all fails

structure Checked (p : Program) : Prop where
  listed : p.site.target.Listed
  prototype : p.site.op.proto = true
  method : TemporalOptions.method p.op = some p.kind
  order : Options.readOrder p.kind p.site.family = some (p.reads.map Options.Step.get ++ p.rest)
  layout : p.permits = true
  input : TemporalInvalid.appropriate p.site.family p.first.input = true
  aux : p.auxiliary = true
  nonempty : p.arguments.isEmpty = false
  bad : p.arguments.all fails = true

theorem checked {p : Program} (ok : check p = true) : Checked p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨listed,proto⟩,op⟩,order⟩,shape⟩,input⟩,aux⟩,ne⟩,bad⟩ := ok
  exact ⟨TemporalBuiltin.listed listed,proto,op,order,shape,input,aux,ne,bad⟩

theorem each {e : Expr} {xs : List Expr} (ok : xs.all fails = true) (mem : e ∈ xs) :
    fails e = true := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases mem with
    | head => exact ok.1
    | tail _ m => exact ih ok.2 m

theorem Checked.explains {p} (h : Checked p) {e : Expr} (mem : e ∈ p.arguments) :
    ∃ x, ValueOf e x ∧ Increment.Evaluates (some x) none ∧
      ∀ n, ¬Increment.Evaluates (some x) (some n) := by
  obtain ⟨x,v,err⟩ := fails_iff.mp (each h.bad mem)
  refine ⟨x,v,err,?_⟩
  intro n hit
  cases err.unique hit

end JsProof.Test262.TemporalIncrement
