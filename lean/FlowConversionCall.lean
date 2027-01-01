import FlowErrors
import Test262BigIntConversionCast

/-!
Function calls of the primitive constructors (§§20.3, 21.1–2, 22.1).
Global isNaN and isFinite perform ToNumber. The Number predicates
inspect the argument without conversion. A symbol supplied directly to
String takes a different path from a symbol produced by a user hook.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ConversionCall

def bigResult : Test262.BigIntConversion.Result → Option Reply
  | .value z => some (.ok (big z))
  | .typeError => some (.error .typeError)
  | .syntaxError => some (.error .syntaxError)
  | .rangeError => some (.error .rangeError)
  | .testError => none

def toBig (m : Module) (x : Val) : Action Val :=
  Act.bind (SourceConversion.primitive m (some .number) x) fun v =>
    Act.lift "BigInt conversion" ((Test262.BigIntConversion.invoke v).bind bigResult)

def afterNumeric : Val → Action Val
  | .primitive (.big z) => Act.pure (Flow.number (.ofInt z))
  | .primitive (.number n) => Act.pure (Flow.number n)
  | _ => .blocked "invalid ToNumeric result"

def toNumber (m : Module) (x : Val) : Action Val :=
  Act.bind (SourceConversion.numberOf m x) afterNumeric

def toStringValue (m : Module) (x : Val) : Action Val :=
  match x with
  | .symbol id =>
    match WellKnown.decode id with
    | some w => Act.pure (text (ascii ("Symbol(Symbol." ++ w.name ++ ")")))
    | none => .blocked "symbol description"
  | _ => Act.bind (Errors.render m x) fun s => Act.pure (text s)

def observe (test : Values.Datum → Bool) : Val → Val
  | .primitive d => flag (test d)
  | _ => flag false

def global (m : Module) (test : Values.Datum → Bool) (x : Val) : Action Val :=
  Act.bind (SourceConversion.unaryOp m .pos x) fun v => Act.pure (observe test v)

def invoke (m : Module) (op : ConversionCall) (args : List Val) : Action Val :=
  let x := args.headD .undef
  match op with
  | .boolean => Act.pure (flag (truth x))
  | .string => if args.isEmpty then Act.pure (text []) else toStringValue m x
  | .bigint => toBig m x
  | .number => if args.isEmpty then Act.pure (num 0) else toNumber m x
  | .isFinite => global m Test262.NumberOps.isFinite x
  | .isNaN => global m Test262.NumberOps.isNaN x
  | .finite => Act.pure (observe Test262.NumberOps.isFinite x)
  | .nan => Act.pure (observe Test262.NumberOps.isNaN x)
  | .integer => Act.pure (observe Test262.NumberOps.isInteger x)
  | .safe => Act.pure (observe Test262.NumberOps.isSafeInteger x)

end JsProof.Flow.ConversionCall
