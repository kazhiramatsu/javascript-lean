import Test262RegExpArrowRun
import Test262RegExpArrowScan

/-! Resolve direct and interpolated identifiers to formal indices
before evaluating the callback. Both literal interpolations use the
same name environment as direct property inspections. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpArrow.Parser
open TypedArrayBrands (Tokens Reader)

def fresh (used : List String) (name : String) :=
  RegExpTemplate.Parser.localName ("assertUnreachable" :: used) name

def index (name : String) : List String → Option Nat
  | [] => none
  | a :: more => if a = name then some 0 else (index name more).map Nat.succ

theorem position (ok : index name names = some n) :
    ∃ left right, names = left ++ name :: right ∧ n = left.length ∧ name ∉ left := by
  induction names generalizing n with
  | nil => cases ok
  | cons a ns ih =>
    rw [index] at ok
    split at ok
    next same => subst a;cases ok;exact ⟨[],ns,rfl,rfl,fun no => by cases no⟩
    next ne =>
      obtain ⟨k,rest,rfl⟩ := Objects.Assign.map_some ok
      obtain ⟨left,right,parts,size,free⟩ := ih rest
      rw [parts,size]
      refine ⟨a :: left,right,rfl,rfl,?_⟩
      intro h
      cases h with
      | head => exact ne rfl
      | tail _ bad => exact free bad

def formals : Nat → List String → Reader (List String)
  | _,used,.word v :: .rp :: .word "=>" :: ts => do
    guard (fresh used v)
    return ([v],ts)
  | n+1,used,.word v :: .comma :: ts => do
    guard (fresh used v)
    let (more,tail) ← formals n (v :: used) ts
    return (v :: more,tail)
  | _,_,_ => none

def value (params : List String) : Reader Term
  | .word v :: .dot :: .word field :: tail => do
    guard (identifier field)
    return (.field (← index v params) field,tail)
  | .word v :: tail => do
    return (.arg (← index v params),tail)
  | _ => none

def hole (params : List String) : List Char → Option (Term × List Char)
  | '$' :: '{' :: cs => do
    let (chars,tail) := ArrayScan.ident cs
    let j ← index (String.ofList chars) params
    match tail with
    | '}' :: rest => return (.arg j,rest)
    | '.' :: cs =>
      let (field,'}' :: rest) := ArrayScan.ident cs | none
      let key := String.ofList field
      guard (identifier key)
      return (.field j key,rest)
    | _ => none
  | _ => none

def result (params : List String) (ts : Tokens) : Option (Expression × Tokens) := do
  let .word raw :: tail := ts | none
  if let '`' :: xs := bytes raw then
    let (v,rest) ← hole params xs
    let (w,['`']) ← hole params rest | none
    return (.pair v w,tail)
  let (v,more) ← value params ts
  return (.value v,more)

def expected : Reader Values.Datum
  | .text s :: tail => some (.text s,tail)
  | .decimal n :: tail => if n ≤ 65536 then some (.number (.ofNat n),tail) else none
  | _ => none

def statement (count : String) (params : List String) : Reader Statement
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word v :: .question ::
      .comma :: .decimal n :: .rp :: .semi :: tail => do
    guard (v = count ∧ n ≤ 65536)
    return (.increase (some n),tail)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (v,.comma :: tail) ← expected ts | none
    let (ref,.rp :: .semi :: tail) ← value params tail | none
    return (.compare ref v,tail)
  | .word v :: .question :: .semi :: tail => do
    guard (v = count)
    return (.increase none,tail)
  | _ => none

end JsProof.Test262.RegExpArrow.Parser
