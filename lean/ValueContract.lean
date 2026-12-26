import Contract
import ValueSpec

/- A separate, typed formula language. JSON strings use the unambiguous
   ASCII subset read by the original contract reader. UTF-16 and binary64
   constants have explicit encodings, including unpaired surrogates. -/
set_option backward.match.sparseCases false

namespace JsProof.Values.Spec

abbrev Json := JsProof.Contract.Json
abbrev Fields := List (String × Json)

private def bad (desc : String) : Result α := reject "invalid-contract" desc

private def fields (j : Json) (needed : List String) : Result Fields := do
  let .obj ps := j | bad "expected object"
  if ps.length != needed.length || !needed.all (fun k => ps.any (fun p => p.1 == k)) then
    bad ("expected exactly " ++ String.intercalate ", " needed)
  return ps

private def field (ps : Fields) (key : String) : Result Json := do
  let some v := ps.lookup key | bad ("missing " ++ key)
  return v

private def word (ps : Fields) (key : String) : Result String := do
  let .str v ← field ps key | bad ("expected string at " ++ key)
  return v

private def domain (name : String) : Result Domain := do
  if name == "primitive" then return ⟨.primitive, true⟩
  if name == "string" then return ⟨.string, false⟩
  if name == "string?" then return ⟨.string, true⟩
  if name == "number" then return ⟨.number, false⟩
  if name == "number?" then return ⟨.number, true⟩
  if name == "bigint" then return ⟨.bigint, false⟩
  if name == "bigint?" then return ⟨.bigint, true⟩
  if name == "boolean" then return ⟨.boolean, false⟩
  if name == "boolean?" then return ⟨.boolean, true⟩
  bad "unknown argument type"

private def natural (ds : List Char) : Result Nat := do
  let head :: rest := ds | bad "expected decimal digits"
  if !ds.all digit || (head == '0' && !rest.isEmpty) then bad "invalid decimal digits"
  return ds.foldl (fun n c => n * 10 + (c.toNat - 48)) 0

private def index (raw : String) : Result (Fin 8) := do
  let i ← natural (bytes raw)
  if h : i < 8 then return ⟨i,h⟩ else bad "expected an index from 0 to 7"

private def hexDigit (c : Char) : Result Nat := do
  if digit c then return c.toNat - 48
  if 'A' ≤ c && c ≤ 'F' then return c.toNat - 55
  if 'a' ≤ c && c ≤ 'f' then return c.toNat - 87
  bad "invalid hexadecimal digit"

private def hex (n : Nat) (s : String) : Result Nat := do
  let cs := bytes s
  if cs.length != n then bad "wrong number of hexadecimal digits"
  cs.foldlM (fun a c => do return a * 16 + (← hexDigit c)) 0

private def unit : Json → Result Nat
  | .str u => hex 4 u
  | _ => bad "expected one four-digit UTF-16 code unit"

-- Decimal contracts require exact conversion. Use bits for a rounded or
-- fractional expected value, independent of the source integer converter.
private def number (s : String) : Result Datum := do
  let (neg, ds) := match bytes s with
    | '-' :: tail => (true, tail)
    | cs => (false, cs)
  let n ← natural ds
  if n > 9007199254740992 then bad "use bits above the exact integer boundary"
  return .number (if neg then (Number.ofNat n).negate else Number.ofNat n)

private def ref (param name : String) : Result Unit :=
  if name == "$" ++ param then .ok () else reject "unbound-argument" name

private def test (name : String) : Result Test := do
  if name == "isNull" then return .isNull
  if name == "isUndefined" then return .isUndefined
  if name == "isNullish" then return .isNullish
  if name == "isZero" then return .isZero
  if name == "isNegativeZero" then return .isNegZero
  if name == "isPositiveZero" then return .isPosZero
  if name == "isNaN" then return .isNaN
  if name == "isFinite" then return .isFinite
  bad "unknown predicate"

private def predicate (param : String) : Nat → Json → Result Guard
  | 0, _ => bad "predicate nesting limit"
  | _+1, .boolean b => .ok (.const b)
  | n+1, .arr [.str op, a] => do
    if op == "not" then return .neg (← predicate param n a)
    let .str name := a | bad "expected an argument reference"
    ref param name
    if op == "truthy" then return .truth
    return .test (← test op)
  | n+1, .arr [.str op, a, b] => do
    if op == "hasUnit" then
      let .str name := a | bad "expected an argument reference"
      let .str pos := b | bad "expected a string index"
      ref param name
      return .has (← index pos)
    if op == "and" then return .both (← predicate param n a) (← predicate param n b)
    if op == "or" then return .either (← predicate param n a) (← predicate param n b)
    bad "unknown binary predicate"
  | _, _ => bad "malformed predicate"

private def literal (param s : String) : Result Expect := do
  if let '$' :: _ := bytes s then
    ref param s
    return .arg
  if s == "undefined" then return .lit .undef
  if s == "null" then return .lit .null
  if s == "NaN" then return .lit (.number .nan)
  if s == "Infinity" then return .lit (.number Number.posInfinity)
  if s == "-Infinity" then return .lit (.number Number.negInfinity)
  let some z := signedBigInt (bytes s) | bad "expected a literal or bound argument"
  return .lit (.big z)

private def formula (param : String) : Nat → Json → Result Expect
  | 0, _ => bad "postcondition nesting limit"
  | _+1, .boolean b => .ok (.lit (.flag b))
  | _+1, .str s => literal param s
  | n+1, .arr (.str op :: xs) => do
    if op == "utf16" then return .lit (.text (← xs.mapM unit))
    match xs with
    | [a] =>
      if op == "predicate" then return .predicate (← predicate param n a)
      let .str s := a | bad "expected a string operand"
      if op == "length" then
        ref param s
        return .length
      if op == "number" then return .lit (← number s)
      if op == "bits" then return .lit (.number (Number.ofBits (UInt64.ofNat (← hex 16 s))))
      if op == "text" then return .lit (.text ((bytes s).map Char.toNat))
      bad "unknown value operation"
    | [.str name, .str pos] =>
      if op != "unit" then bad "expected unit"
      ref param name
      return .unit (← index pos)
    | [p,a,b] =>
      if op != "if" then bad "expected conditional"
      return .choose (← predicate param n p) (← formula param n a) (← formula param n b)
    | _ => bad "wrong number of operands"
  | _, _ => bad "malformed result expression"

private def post (param : String) : Nat → Json → Result Expect
  | 0, _ => bad "postcondition nesting limit"
  | n+1, .obj [(key, value)] => do
    if key == "return" then return ← formula param n value
    if key == "throw" then
      let .str name := value | bad "expected error name"
      if name != "TypeError" then bad "expected TypeError"
      return .typeError
    if key == "if" then
      let .arr [p,a,b] := value | bad "expected predicate and two postconditions"
      return .choose (← predicate param n p) (← post param n a) (← post param n b)
    bad "unknown completion"
  | _, _ => bad "expected a single completion"

structure Entry where
  name : String
  param : String
  domain : Domain
  pre : Guard
  post : Expect

private def entry (j : Json) : Result Entry := do
  let ps ← fields j ["name", "args", "pre", "post"]
  let name ← word ps "name"
  if !identifier name then bad "invalid function name"
  let .obj [(arg, .str ty)] ← field ps "args" | bad "expected exactly one argument"
  if !identifier arg then bad "invalid argument name"
  return ⟨name, arg, ← domain ty, ← predicate arg 64 (← field ps "pre"),
    ← post arg 64 (← field ps "post")⟩

def parseAll (file spec : String) : Result (List Entry) := do
  let ps ← fields (← JsProof.Contract.parseJson spec) ["schema","module","mode","functions"]
  if (← word ps "schema") != "js-lean.values/1" then bad "unknown value contract schema"
  if (← word ps "mode") != "strict-module" then bad "expected strict-module"
  if (← word ps "module") != file then reject "module-mismatch" "wrong module name"
  let .arr entries ← field ps "functions" | bad "expected a functions array"
  entries.mapM entry

end JsProof.Values.Spec
