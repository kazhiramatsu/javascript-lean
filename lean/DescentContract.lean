import DescentCheck
import Contract

/-!
One explicit certificate request for one unary function. The precondition
describes the arithmetic progression base + stride*k for natural k. Both
constants must match the source declaration and the argument must be a
BigInt. The JSON parser rejects duplicate keys after ASCII unescaping.
-/

set_option backward.match.sparseCases false

namespace JsProof.Descent

deriving instance Lean.ToExpr for Quadratic

namespace Spec

abbrev Json := JsProof.Contract.Json
abbrev Fields := List (String × Json)

structure Entry where
  name : String
  param : String
  base : Int
  stride : Nat
  post : Quadratic
  deriving Repr, Lean.ToExpr

private def bad (message : String) : Result α := reject "invalid-contract" message

private def fields (j : Json) (keys : List String) : Result Fields := do
  let .obj pairs := j | bad "expected an object"
  if pairs.length != keys.length || !keys.all (fun k => pairs.any (fun p => p.1 == k)) then
    bad ("expected exactly the fields " ++ String.intercalate ", " keys)
  return pairs

private def field (pairs : Fields) (key : String) : Result Json := do
  let some j := pairs.lookup key | bad ("missing " ++ key)
  return j

private def string (pairs : Fields) (key : String) : Result String := do
  let .str s ← field pairs key | bad ("expected a string at " ++ key)
  return s

private def natural (pairs : Fields) (key : String) : Result Int := do
  let some i := decimalBigInt (bytes (← string pairs key))
    | bad ("expected an unsigned decimal BigInt at " ++ key)
  return i

private def integer (pairs : Fields) (key : String) : Result Int := do
  let some i := signedBigInt (bytes (← string pairs key))
    | bad ("expected a signed decimal BigInt at " ++ key)
  return i

def parseOne (file text : String) : Result Entry := do
  let root ← fields (← JsProof.Contract.parseJson text) ["schema", "module", "mode", "functions"]
  if (← string root "schema") != "js-lean.descent/1" then bad "expected js-lean.descent/1"
  if (← string root "mode") != "strict-module" then bad "expected strict-module"
  if (← string root "module") != file then reject "module-mismatch" "wrong module name"
  let .arr [entry] ← field root "functions" | bad "expected exactly one function"
  let item ← fields entry ["name", "args", "pre", "post"]
  let name ← string item "name"
  let .obj [(param, .str ty)] ← field item "args" | bad "expected exactly one argument"
  if !identifier name || !identifier param || name == param then bad "invalid function or argument"
  if ty != "bigint" then bad "expected a bigint argument"
  let pre ← fields (← field item "pre") ["base", "stride"]
  let base ← natural pre "base"
  let stride := (← natural pre "stride").toNat
  if stride = 0 then bad "expected a positive stride"
  let post ← fields (← field item "post") ["square", "linear", "constant", "scale"]
  let q : Quadratic := ⟨← integer post "square", ← integer post "linear",
    ← integer post "constant", ← integer post "scale"⟩
  if q.scale = 0 then bad "expected a nonzero scale"
  return ⟨name, param, base, stride, q⟩

end Spec

/-- Plain data reified by the driver. Rebuilding the declaration from
    this data enforces the additive operation and positive stride. -/
structure Program where
  name : String
  param : String
  offset : Nat
  exported : Bool
  base : Int
  seed : Int
  stridePred : Nat
  post : Quadratic
  deriving Repr, Lean.ToExpr

def Program.scheme (p : Program) : Scheme :=
  ⟨p.base, p.seed, .add, p.stridePred + 1, Nat.succ_pos _⟩

def Program.declaration (p : Program) : Source.Declaration :=
  ⟨p.exported, p.name, p.param, p.scheme⟩

def Program.entry (p : Program) : Spec.Entry :=
  ⟨p.name, p.param, p.base, p.scheme.stride, p.post⟩

def sourceOffset (source : String) : Nat := ((bytes source).takeWhile whitespace).length

def link (offset : Nat) (d : Source.Declaration) (e : Spec.Entry) : Result Program := do
  if e.name != d.name then reject "missing-contract" d.name offset
  if e.param != d.parameter then reject "argument-mismatch" d.parameter offset
  if e.base ≠ d.scheme.base ∨ e.stride ≠ d.scheme.stride then
    reject "precondition-mismatch" "base and stride must match the declaration" offset
  if e.post.scale = 0 then reject "invalid-contract" "expected a nonzero scale"
  match d.scheme.op with
  | .add =>
    return ⟨d.name, d.parameter, offset, d.exported, d.scheme.base, d.scheme.seed,
      d.scheme.stride - 1, e.post⟩
  | _ => reject "unsupported-descent" "quadratic checking requires an additive recurrence" offset

def frontend (file source spec : String) : Result Program := do
  let d ← Source.parseOne source
  let e ← Spec.parseOne file spec
  link (sourceOffset source) d e

/-- The certificate must replay both inputs with exactly the same names,
    progression and postcondition. The program and offset are checked
    independently of the executable frontend that suggested them. -/
structure Bound (file source spec : String) (p : Program) : Prop where
  parsed : Source.Corresponds source p.declaration
  specified : Spec.parseOne file spec = .ok p.entry
  offset : sourceOffset source = p.offset
  nonzero : p.post.scale ≠ 0
  linked : link p.offset p.declaration p.entry = .ok p

theorem Bound.frontend {file source spec p} (h : Bound file source spec p) :
    JsProof.Descent.frontend file source spec = .ok p := by
  have parsed := h.parsed
  unfold Source.Corresponds at parsed
  unfold JsProof.Descent.frontend
  rw [parsed, h.specified, h.offset]
  exact h.linked

theorem Bound.unique {file source spec p q}
    (a : Bound file source spec p) (b : Bound file source spec q) : p = q :=
  Except.ok.inj (a.frontend.symm.trans b.frontend)

end JsProof.Descent
