import Test262DataViewAccessMetadata

/-! No helpers are required for invalid receiver tests. In this fragment
fixed shared buffers occur only as values lacking [[DataView]]. They
may be bound and passed to a brand check. No operation can access,
transfer, resize or detach their backing memory. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.DataViewAccess
open TypedArrayBrands

abbrev lexAll := DataViewScan.lexAll

inductive Program where
  | rejected (getter : Objects.DataViews.Getter) (bare : Bool) (expected : Objects.DataViews.Error)
  | shared (script : DataViewBrand.Program)
  | inspect (getter : Objects.DataViews.Getter) (noSetter : Bool) (typeOf : Values.Text)
  | metadata (target : DataViewBrand.Target) (property : String) (claims : Claims)
  | tag (text : Values.Text) (claims : Claims)
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Bool
  | .rejected .. | .shared .. => false
  | .inspect .. | .metadata .. | .tag .. => true

theorem buffer_rejected {s : Store} {id n : Nat}
    (seen : s.node id = some (.allocated (.buffer (.live n)))) (target : DataViewBrand.Target) :
    target.Rejected s (.object id) := by
  apply DataViewBrand.Target.rejects
  rw [Objects.DataViews.read,DataViewTable.slots,seen]
  rfl

theorem fresh_buffer (s : Store) (n : Nat) (target : DataViewBrand.Target) :
    target.Rejected (s.push (.buffer (.live n))) (.object s.next) :=
  buffer_rejected (fresh_node _ _) target

namespace Parser

def invocation (extracted : Option (String × Objects.DataViews.Getter)) :
    Tokens → Option Program
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word error :: .comma ::
    .word "function" :: .lp :: .rp :: .lc :: xs => do
    let expected ← match error with
      | "TypeError" => some Objects.DataViews.Error.typeError
      | "RangeError" => some Objects.DataViews.Error.rangeError
      | _ => none
    let (g,rest) ← match extracted,xs with
      | none,.word "DataView" :: .dot :: .word "prototype" :: .dot :: .word key :: rest =>
        (DataViewTable.accessor (.named key)).map (fun g => (g,rest))
      | some (name,g),.word fn :: .lp :: .rp :: rest =>
        if fn = name then some (g,rest) else none
      | _,_ => none
    let .semi :: .rc :: rest := rest | none
    let [] ← AccessorScripts.Parser.endAssertion rest | none
    return .rejected g extracted.isSome expected
  | _ => none

def brandOnly : Atom → Bool
  | .dataView .. => false
  | _ => true

def step (fn : String) : Reader (Bool × DataViewBrand.Statement)
  | .word "var" :: .word name :: .gt :: .word "new" :: .word "SharedArrayBuffer" ::
      .lp :: xs => do
    guard (DataViewRange.Parser.localId name && name != fn)
    let (n,.semi :: rest) ← TypedArrayBrands.Parser.size xs | none
    return ((true,.bind name (.arrayBuffer n)),rest)
  | xs => do
    let (s,rest) ← DataViewBrand.Parser.statement fn xs
    match s with
    | .bind name init => guard (DataViewRange.Parser.localId name && brandOnly init)
    | .test _ arg => guard (brandOnly arg)
    return ((false,s),rest)

def statements (fn : String) : Nat → Tokens → Option (Bool × List DataViewBrand.Statement)
  | _,[] => some (false,[])
  | 0,_ => none
  | n+1,ts => do
    let ((uses,s),rest) ← step fn ts
    let (tail,more) ← statements fn n rest
    return (uses || tail,s :: more)

def fresh (fn : String) (target : DataViewBrand.Target) (ts : Tokens) : Option Program := do
  let (true,body) ← statements fn ts.length ts | none
  guard (body.any DataViewBrand.tested)
  return .shared ⟨target,body⟩

end Parser
end JsProof.Test262.DataViewAccess
