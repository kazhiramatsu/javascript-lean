import Test262BinaryExpr

/-!
Builtin projections for primitive arguments and fresh wrappers.
A throwing conversion and the unsupported conversion paths stay distinct.
A Number constructor accepts an explicit BigInt, while unary plus and
the global isNaN operation require ToNumber.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryScript
open Values Objects
open GeneratorMeta (V key str flag num unpack repack guarded)
open Objects.Compound (Binary)
open ObjectBox (World State)

def number (n : Number) : V := .primitive (.number n)

def toNumber (h : World) (allowBig : Bool) (v : V) : Step :=
  forward (converted .sub h v) fun x t =>
    match x with
    | .primitive (.big z) =>
      if allowBig then done t (number (.ofInt z)) else fail t .typeError
    | .primitive (.number _) => done t x
    | _ => none

def minus (h : World) (v : V) : Step :=
  forward (converted .sub h v) fun x t =>
    match x with
    | .primitive (.number n) => done t (number n.negate)
    | .primitive (.big i) => done t (.primitive (.big (-i)))
    | _ => none

def complement (h : World) (v : V) : Step :=
  forward (converted .sub h v) fun x t =>
    match x with
    | .primitive (.number n) =>
      done t (number (.ofInt (-(Compound.ArithmeticNumber.signed
        (Compound.ArithmeticNumber.unsigned n)) - 1)))
    | .primitive (.big i) => done t (.primitive (.big (Big.complement i)))
    | _ => none

def unary (op : Unary) (v : V) (h : World) : Step :=
  match op with
  | .discard => done h .undef
  | .not => done h (flag (!ObjectBox.truth v))
  | .typeOf => done h (ObjectBox.typeof h v)
  | .negative => minus h v
  | .positive => toNumber h false v
  | .complement => complement h v

def boxed (mode : Boxing.Mode) (v : V) (h : World) : Step := do
  let (object,t) ← ObjectBox.applyObject h mode v
  done t object

def construct (ctor : Bool) (v : V) (h : World) : Step :=
  if ctor then boxed .construct v h else done h v

def callString (ctor : Bool) (arg : Option V) (h : World) : Step :=
  match arg with
  | none => construct ctor (str "") h
  | some (.symbol _) => if ctor then fail h .typeError else none
  | some (.object _) => none
  | some x => do construct ctor (.primitive (.text (← toText x))) h

def nanTest : V → Bool
  | .primitive (.number n) => n.isNaN
  | _ => false

def invoke (ctor : Bool) (op : Builtin) (arg : Option V) (h : World) : Step :=
  let v := arg.getD .undef
  match op with
  | .object => boxed (if ctor then .construct else .call) v h
  | .number =>
    if arg.isSome then forward (toNumber h true v) (construct ctor)
    else construct ctor (num 0) h
  | .boolean => construct ctor (flag (ObjectBox.truth v)) h
  | .string => callString ctor arg h
  | .symbol =>
    if ctor then fail h .typeError else
    match v with
    | .symbol _ => fail h .typeError
    | .object _ => none
    | _ => done (ObjectBox.freshSymbol h).2 (ObjectBox.freshSymbol h).1
  | .numberIsNaN => if ctor then fail h .typeError else done h (flag (nanTest v))
  | .isNaN =>
    if ctor then fail h .typeError else
    forward (toNumber h false v) fun n t => done t (flag (nanTest n))

theorem big_cast (h : World) (i : Int) :
    invoke false .number (some (.primitive (.big i))) h = done h (number (.ofInt i)) ∧
    unary .positive (.primitive (.big i)) h = fail h .typeError ∧
    invoke false .isNaN (some (.primitive (.big i))) h = fail h .typeError ∧
    invoke false .numberIsNaN (some (.primitive (.big i))) h = done h (flag false) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem boxed_iff (mode : Boxing.Mode) (v : V) (h : World) :
    boxed mode v h = some (.ok result,t) ↔
      ObjectBox.applyObject h mode v = some (result,t) := by
  unfold boxed
  cases ObjectBox.applyObject h mode v with
  | none => constructor <;> intro ok <;> cases ok
  | some pair =>
    obtain ⟨w,u⟩ := pair
    constructor <;> intro ok <;> cases ok <;> rfl

theorem symbol_ids (h : World) :
    (ObjectBox.freshSymbol h).1 ≠ (ObjectBox.freshSymbol (ObjectBox.freshSymbol h).2).1 := by
  intro eq
  exact Nat.ne_of_lt (Nat.lt_succ_self h.extra.symbols) (Objects.Value.symbol.inj eq)

theorem logical_not (v : V) (h : World) :
    unary .not v h = done h (flag (!ObjectBox.truth v)) := rfl

end JsProof.Test262.BinaryScript
