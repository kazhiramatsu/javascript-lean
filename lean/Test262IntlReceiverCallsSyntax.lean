import ObjectIntlEntry
import Test262IntlBrandRealm

/-!
Four service prototypes. Preserve the invocation shape and whether
arguments have already been evaluated. A direct property access
invokes the getter before the outer call could receive arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlReceiverCalls
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl (Service)
open Intl.Entry (Step)
open IntlBrand (Site r)

inductive API where
  | collate | dateFormat | numberFormat
  | dateRange | dateRangeParts | dateParts | numberParts
  | collateResult | dateResult | numberResult | displayResult
  deriving Repr, Lean.ToExpr, DecidableEq

def API.step : API → Step
  | .collate | .collateResult => .direct .collator
  | .dateFormat | .dateResult => .optional .date
  | .numberFormat | .numberResult => .optional .number
  | .dateRange | .dateRangeParts | .dateParts => .direct .dateTime
  | .numberParts => .direct .number
  | .displayResult => .direct .display

def API.service (f : API) := f.step.service
def API.name : API → String
  | .collate => "compare"
  | .dateFormat | .numberFormat => "format"
  | .dateRange => "formatRange"
  | .dateRangeParts => "formatRangeToParts"
  | .numberParts | .dateParts => "formatToParts"
  | _ => "resolvedOptions"
def API.getter : API → Bool
  | .collate | .dateFormat | .numberFormat => true
  | _ => false
def API.site (f : API) : Site := ⟨f.service.name,f.name,f.getter,false⟩
def API.hasDates (f : API) := decide (f = .dateRange ∨ f = .dateRangeParts)

inductive Target where
  | undef | null | truth (x : Bool) | amount (x : Nat) | text (x : Text) | symbol
  | literal | array | clock | proto | names | ctor | foreignDate
  deriving Repr, Lean.ToExpr, DecidableEq

def Target.value : Target → V
  | .undef => .undef
  | .null => .primitive .null
  | .truth x => flag x
  | .amount x => num x
  | .text x => .primitive (.text x)
  | .symbol => .symbol Symbols.firstFree
  | .literal => .object 12
  | .array => .object 13
  | .clock => .object 15
  | .proto => .object r.holder
  | .names => .object r.root
  | .ctor => .object r.ctor
  | .foreignDate => .object 19

inductive Access where
  | local | property | viaCall
  deriving Repr, Lean.ToExpr, DecidableEq

structure Attempt where
  access : Access
  receiver : Target
  deriving Repr, Lean.ToExpr

/-- Ordinary call, accessor read before evaluating arguments,
    one forEach, or an outer names loop with an inner forEach. -/
inductive Program where
  | calls (api : API) (dates : Option (Text × Text)) (list : List Attempt)
  | getter (api : API)
  | single (api : API) (targets : List Target)
  | nested (getter method : API) (targets : List Target)
  deriving Repr, Lean.ToExpr

def API.args (f : API) : List V :=
  if f.hasDates then [.object 15,.object 16] else []
end JsProof.Test262.IntlReceiverCalls
