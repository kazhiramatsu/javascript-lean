import FlowBinaryOperator

/-!
For Number and global isNaN, conversion completes before boxing or
testing. Number.isNaN skips coercion. Resolve typeof on syntactic
identifier references separately so a missing binding need not throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryComposition
open Values Objects BinaryScript
open GeneratorMeta (V key str flag num)
open Objects.Compound (Binary)
open Flow.Effect (Implements)

variable {sys : Runtime} {h t u : World} {strict : Bool} {r : Reply}
  {v x y : V} {fault : Fault} {e left right : BinaryScript.Expr}
variable {p : Term} {run : Effect} {op : BinaryScript.Unary}

def numberPlan (allowBig : Bool) (x : V) : Term :=
  next (convert .sub x) fun v =>
    match v with
    | .primitive (.big z) =>
      if allowBig then value (number (.ofInt z)) else raise .typeError
    | .primitive (.number _) => value v
    | _ => .blocked "invalid numeric conversion"

theorem number_matches (allowBig : Bool) (x : V) :
    Implements sys (numberPlan allowBig x) (fun h => toNumber h allowBig x) := by
  let k (v : V) (t : World) : Step :=
    match v with
    | .primitive (.big z) =>
      if allowBig then done t (number (.ofInt z)) else fail t .typeError
    | .primitive (.number _) => done t v
    | _ => none
  unfold numberPlan
  apply next_matches (g:=k) (convert_matches .sub x)
  intro v
  cases v with
  | primitive d =>
    cases d with
    | big z =>
      cases allowBig with
      | true => exact value_matches _
      | false => exact raise_matches _
    | number => exact value_matches _
    | _ => exact Implements.blocked _
  | _ => exact Implements.blocked _

def invokePlan (ctor : Bool) (op : Builtin) (arg : Option V) : Term :=
  match op with
  | .number =>
    match arg with
    | some v => next (numberPlan true v) fun x => atom (construct ctor x)
    | none => atom (construct ctor (num 0))
  | .isNaN =>
    if ctor then raise .typeError else
    next (numberPlan false (arg.getD .undef)) fun x => value (flag (nanTest x))
  | .numberIsNaN => if ctor then raise .typeError else value (flag (nanTest (arg.getD .undef)))
  | .object | .string | .boolean | .symbol => atom (BinaryScript.invoke ctor op arg)

theorem invoke_matches (ctor : Bool) (op : Builtin) (arg : Option V) :
    Implements sys (invokePlan ctor op arg) (BinaryScript.invoke ctor op arg) := by
  cases op with
  | number =>
    cases arg with
    | none => exact atom_matches _
    | some v => exact next_matches (number_matches true v) fun x => atom_matches (construct ctor x)
  | isNaN =>
    cases ctor with
    | true => exact raise_matches _
    | false => exact next_matches (number_matches false (arg.getD .undef)) fun x =>
        value_matches (flag (nanTest x))
  | numberIsNaN =>
    cases ctor with
    | true => exact raise_matches _
    | false => exact value_matches _
  | _ => exact atom_matches _

def unaryPlan (op : BinaryScript.Unary) (arg : BinaryScript.Expr) (p : Term) : Term :=
  match op with
  | .typeOf =>
    match arg.identifier with
    | some x => .read fun h => value (typeOf h ((BinaryScript.lookup h x).getD .undef))
    | none => next p fun v => atom (unary .typeOf v)
  | .positive => next p (numberPlan false)
  | .negative | .complement | .not | .discard => next p fun v => atom (unary op v)

theorem unary_matches (strict : Bool) (op : BinaryScript.Unary) (arg : BinaryScript.Expr)
    (child : Implements sys p (evaluate strict arg)) :
    Implements sys (unaryPlan op arg p) (evaluate strict (.unary op arg)) := by
  cases op with
  | typeOf =>
    intro s result t
    rw [unaryPlan,evaluate]
    cases arg.identifier with
    | some x =>
      rw [Flow.Runs.read_iff]
      exact value_matches _
    | none => exact next_matches child fun v => atom_matches (unary .typeOf v)
  | positive => exact next_matches child (number_matches false)
  | _ => exact next_matches child fun v => atom_matches (unary _ v)

theorem big_inputs (z : Int) (h : World) :
    Flow.Runs sys (invokePlan false .number (some (.primitive (.big z)))) h
        (.ok (number (.ofInt z))) h ∧
    Flow.Runs sys (numberPlan false (.primitive (.big z))) h (.error .typeError) h ∧
    Flow.Runs sys (invokePlan false .isNaN (some (.primitive (.big z)))) h (.error .typeError) h ∧
    Flow.Runs sys (invokePlan false .numberIsNaN (some (.primitive (.big z)))) h
        (.ok (flag false)) h :=
  let eq := big_cast h z
  ⟨(invoke_matches _ _ _).mpr eq.1,(number_matches _ _).mpr eq.2.1,
    (invoke_matches _ _ _).mpr eq.2.2.1,(invoke_matches _ _ _).mpr eq.2.2.2⟩

end JsProof.Test262.BinaryComposition
