import Test262BoxedTransfer

/-! Direct calls and transplanted methods on fresh receivers. All
statements can be proved independently because the only state touched
by a statement belongs to its freshly initialized receiver. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.BoxedMethod
open Objects BoxedBrand
open Values (Datum Number)

structure Direct where
  method : BoxedBrand.Method
  receiver : Option Receiver
  args : List Datum
  expected : Datum
  deriving Repr, Lean.ToExpr

def Direct.base (x : Direct) :=
  if x.receiver.isSome then freshId else x.method.family.proto

def Direct.home (x : Direct) :=
  match x.receiver with
  | none => initial
  | some r => r.heap .posZero

def Direct.safe (x : Direct) :=
  match x.receiver with
  | none => true
  | some r => r.valid && decide (r.proto = x.method.family.proto) &&
      (r.node.own (PrimitiveHome.key x.method.name)).isNone

def Direct.argsOf (x : Direct) := x.args.map Objects.Value.primitive

def Direct.check (x : Direct) :=
  x.safe && decide (invoke x.method x.home.extra.slots (.object x.base) x.argsOf =
    .normal (.primitive x.expected))

theorem resolves (x : Direct) (valid : x.safe = true) :
    Reads x.home x.base x.method.name x.method.id 2 := by
  cases x with
  | mk m r args expected =>
    cases r with
    | none => exact fun call => (method m call).mono (by decide)
    | some y =>
      rw [Direct.safe,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at valid
      intro call
      have parent : y.node.prototype = some m.family.proto := congrArg some valid.1.2
      exact ⟨_,.parent (cell _ _) (Option.isNone_iff_eq_none.mp valid.2) parent
        (.own (keeps _ _ (BoxedBrand.home _)) (own m)),.data⟩

structure Returned (x : Direct) : Prop where
  original : Linked x.method
  read : Reads x.home x.base x.method.name x.method.id 2
  brand : ∃ d, ThisValue x.method.family x.home.extra.slots (.object x.base) d ∧
    x.method.result d = x.expected
  success : ∀ extra, invoke x.method x.home.extra.slots (.object x.base) extra =
    .normal (.primitive x.expected)

theorem returned {x : Direct} (ok : x.check = true) : Returned x := by
  rw [Direct.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨linked _,resolves x ok.1,?_,fun _ => ok.2⟩
  have done := ok.2
  rw [invoke] at done
  cases hit : unbox x.method.family x.home.extra.slots (.object x.base) with
  | none => rw [hit] at done;cases done
  | some d =>
    rw [hit] at done
    exact ⟨d,unbox_iff.mp hit,Objects.Value.primitive.inj (Objects.Completion.normal.inj done)⟩

inductive Handler where
  | throws | caught
  deriving Repr, Lean.ToExpr

inductive Error where
  | typeError | referenceError | rangeError
  deriving Repr, Lean.ToExpr, DecidableEq

structure Loan where
  transfer : Transfer
  args : List Datum
  handler : Handler
  expected : Error
  deriving Repr, Lean.ToExpr

def Loan.argsOf (q : Loan) := q.args.map Objects.Value.primitive

def Loan.check (q : Loan) :=
  let x := q.transfer
  (x.valid && decide (q.expected = .typeError)) &&
    (unbox x.method.family (x.receiver.heap .posZero).extra.slots (.object freshId)).isNone

def Committed (x : Transfer) (now : Number) : Prop :=
  match x.mode with
  | .assign => ∀ call : Calls State, Objects.Set call (x.before now) freshId x.key x.value
      (.object freshId) 3 (.normal true,x.after now)
  | .define => ∀ hooks : Objects.Properties.Hooks State,
    Objects.Properties.defineProperty .object hooks (x.before now) 2 (.object freshId) x.key
      (.object 22) = some (.normal (.object freshId),x.after now)

theorem committed {x : Transfer} (valid : x.valid = true) (now : Number) : Committed x now := by
  rw [Committed]
  cases h : x.mode with
  | assign => exact assigned valid h now
  | define => exact defined valid h now

-- The fallback Test262Error after a successful call in a try-block is
-- unreachable. A catch observes the thrown object's prototype chain.
inductive Recognized : Handler → Error → Objects.Completion Objects.Value → Prop where
  | throws : Recognized .throws .typeError .typeError
  | caught : TypeErrorWitness → Recognized .caught .typeError .typeError

structure Rejected (x : Transfer) (args : List Objects.Value) (handler : Handler)
    (expected : Error) (now : Number) : Prop where
  binding : Reads (x.receiver.heap now) 1 x.method.family.name x.method.family.ctor
  prototype : Reads (x.receiver.heap now) x.method.family.ctor "prototype" x.method.family.proto
  original : Reads (x.receiver.heap now) x.method.family.proto x.method.name x.method.id
  write : Committed x now
  read : Reads (x.after now) freshId x.name x.method.id
  frame : (x.after now).extra = (x.receiver.heap now).extra ∧
    ∀ i, i ≠ freshId → (x.after now).node i = (x.before now).node i
  wrong : ∀ d, ¬ThisValue x.method.family (x.after now).extra.slots (.object freshId) d
  observed : ∀ format, Recognized handler expected
    (x.method.call (x.after now).extra.slots (.object freshId) args format)

theorem rejected {q : Loan} (ok : q.check = true) (now : Number) :
    Rejected q.transfer q.argsOf q.handler q.expected now := by
  dsimp only [Loan.check] at ok
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none] at ok
  obtain ⟨a,b,c⟩ := live q.transfer now
  have missing : unbox q.transfer.method.family (q.transfer.after now).extra.slots
      (.object freshId) = none := by
    rw [(transfer_frame q.transfer now).1,clock_free q.transfer.receiver now .posZero]
    exact ok.2
  refine ⟨a,b,c,committed ok.1.1 now,installed _ _,transfer_frame _ _,?_,?_⟩
  · intro d yes
    have conflict := unbox_iff.mpr yes
    rw [missing] at conflict
    cases conflict
  intro format
  rw [ok.1.2,Borrowed.rejected missing]
  cases q.handler
  · exact .throws
  · exact .caught type_error_instance

inductive Statement where
  | direct (d : Direct)
  | loan (q : Loan)
  deriving Repr, Lean.ToExpr

def Statement.check : Statement → Bool
  | .direct d => d.check
  | .loan q => q.check

def Statement.Proved : Statement → Prop
  | .direct d => Returned d
  | .loan q => ∀ now, Rejected q.transfer q.argsOf q.handler q.expected now

abbrev Program := List Statement
def check (p : Program) := !p.isEmpty && p.all Statement.check
def Verified (p : Program) : Prop := p.isEmpty = false ∧ BigIntMethod.Visits Statement.Proved p

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.not_eq_true'] at ok
  refine ⟨ok.1,BigIntMethod.all ?_ ok.2⟩
  intro s hit
  cases s with
  | direct => exact returned hit
  | loan => exact rejected hit

end JsProof.Test262.BoxedMethod
