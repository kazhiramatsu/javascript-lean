import Test262DateArgumentResults

/-! A closure returns the current lexical value, possibly a Symbol.
Chronological events and object identity are carried across all rows. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.DateCoercion
open Objects Objects.Dates DateArgument
open DateHintRealm (symbol)
open GeneratorMeta (V key)
open Values (Text)

inductive Input where
  | number (a : DateFields.Term)
  | flag (b : Bool)
  | undef
  | nil
  | symbol
  | text (s : Text)
  deriving Lean.ToExpr

def eval : Input → Option V
  | .number a => do return .primitive (.number (← DateFields.number a))
  | .flag b => some (.primitive (.flag b))
  | .undef => some .undef
  | .nil => some (.primitive .null)
  | .symbol => some (.symbol symbol)
  | .text s => some (.primitive (.text s))

inductive Assigned (w : Store) : Input → V → Prop where
  | number : DateFields.Numbered a n → Assigned w (.number a) (.primitive (.number n))
  | flag : Assigned w (.flag b) (.primitive (.flag b))
  | undef : Assigned w .undef .undef
  | nil : Assigned w .nil (.primitive .null)
  | symbol : IntrinsicOwn.Reads w.heap 10 (key "toPrimitive") (.symbol symbol) →
      Assigned w .symbol (.symbol symbol)
  | text : Assigned w (.text s) (.primitive (.text s))

theorem assigned {w a v} (pre : Ready w) (ok : eval a = some v) : Assigned w a v := by
  cases a with
  | number =>
    rw [eval] at ok
    obtain ⟨_,got,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok; exact .number (DateFields.numbered got)
  | symbol => cases ok; exact .symbol (IntrinsicOwn.HasSlot.read pre.named)
  | flag => cases ok; exact .flag
  | undef => cases ok; exact .undef
  | nil => cases ok; exact .nil
  | text => cases ok; exact .text

structure Row where
  input : Input
  expected : Expect
  deriving Lean.ToExpr

abbrev Program := List Row
def Row.ok (r : Row) := (eval r.input).any fun x =>
  (Argument.primitive x).any (compares r.expected)
def check (p : Program) := p.all Row.ok

inductive Runs : Store → Program → Store → Prop where
  | done : Runs w [] w
  | step : Assigned w r.input x → Execute (DateArgument.bind w x) (c,(invoked w x).heap) →
      Observed (invoked w x) r.expected c t → Runs t rows u → Runs w (r::rows) u

theorem run {w p} (pre : Ready w) (ok : check p = true) : ∃ t, Runs w p t := by
  induction p generalizing w with
  | nil => exact ⟨_,.done⟩
  | cons a rest ih =>
    rw [check,List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨first,tail⟩ := ok
    unfold Row.ok at first
    cases input : eval a.input with
    | none => rw [input] at first; cases first
    | some x =>
      rw [input] at first
      change (Argument.primitive x).any (compares a.expected) = true at first
      cases got : Argument.primitive x with
      | none => rw [got] at first; cases first
      | some c =>
        rw [got] at first
        have invoked := pre.returned (Argument.primitive_iff.mp got)
        obtain ⟨_,seen,ready⟩ := observed (a := a.expected) (pre.after x) invoked first
        obtain ⟨_,more⟩ := ih ready tail
        exact ⟨_,.step (assigned pre input) invoked seen more⟩

def event : DateJSONCall.Event := ⟨23,target,[Conversion.Exotic.argument none]⟩

theorem history {w p t} (steps : Runs w p t) :
    t.heap.extra.events = w.heap.extra.events ++ List.replicate p.length event := by
  induction steps with
  | done => rw [List.length_nil,List.replicate_zero,List.append_nil]
  | step _ _ obs _ ih =>
    rw [ih,obs.keeps.1,events,List.append_assoc,List.length_cons,List.replicate_succ]
    rfl

def Verified (p : Program) := Installed ∧ ∃ t, Runs initial p t ∧
    t.heap.extra.events = List.replicate p.length event

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨t,steps⟩ := run ready ok
  exact ⟨installed,t,steps,history steps⟩

end JsProof.Test262.DateCoercion
