import Test262RegExpTemplateScan
import ObjectRegExpRangeInvalid
import Test262RegExpDynamicChecks

/-! The reader accepts valid ranges as well as invalid ones. It is
the checker that determines whether each syntax assertion holds. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.RegExpRangeEval
open Objects
open RegExpRangeInvalid (rejects Rejected rejected)
open RegExpDynamicChecks (Extends Ran Expected)
open RegExpLineTable (thunk)
open RegExpInvalid (syntaxPrototype)
open Values (Text)
open TypedArrayBrands (Tokens Reader)

abbrev Program := List Text
abbrev lexAll := RegExpTemplateScan.lexAll

def step : Reader Text
  | .word "assert"::.dot::.word "throws"::.lp::.word "SyntaxError"::.comma::
    .lp::.rp::.word "=>"::.word "eval"::.lp::.text s::.rp::.rp::.semi::ts =>
    some (s,ts)
  | _ => none

def rows : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,ts => do
    let (s,xs) ← step ts
    guard (RegExpRangeInvalid.parse s).isSome
    return s::(← rows n xs)
  | _,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts && !ts.isEmpty)
  rows 64 (ts.map Lex.Token.kind)

def check (xs : Program) := xs.all (RegExpDynamicChecks.checks rejects)

def Verified (xs : Program) :=
  ∃ t, Ran Rejected JsProof.Test262.RegExpLine.initial xs t ∧ Extends t

theorem verified (ok : check xs = true) : Verified xs :=
  RegExpDynamicChecks.sequence (fun _ => rejected) (fun _ _ old => old) ok

theorem Verified.permitted (ok : Verified xs)
    (grant : ∀ s ∈ xs, allow s = true) (mem : source ∈ xs) :
    ∃ h, Expected Rejected h source ∧
      RegExpDynamicSyntax.evaluate allow rejects source syntaxPrototype (thunk h) =
        some (.throwValue (.object (RegExpDynamicChecks.next h).1),
          (RegExpDynamicChecks.next h).2) := by
  obtain ⟨_,steps,_⟩ := ok
  obtain ⟨h,expect⟩ := steps.each mem
  exact ⟨h,expect,(RegExpDynamicSyntax.evaluate_iff (fun _ => rejected)).mpr
    (expect.throws allow (grant _ mem))⟩

end JsProof.Test262.RegExpRangeEval
