import Test262FunctionNameBindingDefault

/-! All three loops use the original table. Each loop obtains a fresh iterator and each binding operates on a fresh function and fresh locals. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameBinding
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameFor (Sample Form Pair Checked checked title Created created)

def regionCheck (k : Site) (b : Block) (xs : List Sample) :=
  FunctionNameFor.checkAll (checkBoth k b) xs

theorem region_ok {k b xs} (strict : Bool) (ok : regionCheck k b xs = true) :
    Checked (Both strict k b) xs := checked (both strict) ok

def check (p : Program) :=
  regionCheck .field p.fields p.samples && regionCheck .element p.items p.samples &&
    regionCheck .parameter p.params p.samples

def Verified (p : Program) := ∀ strict,
  Checked (Both strict .field p.fields) p.samples ∧ Checked (Both strict .element p.items) p.samples ∧
    Checked (Both strict .parameter p.params) p.samples

theorem combined {p : Program} (a : regionCheck .field p.fields p.samples = true)
    (b : regionCheck .element p.items p.samples = true)
    (c : regionCheck .parameter p.params p.samples = true) : Verified p :=
  fun strict => ⟨region_ok strict a,region_ok strict b,region_ok strict c⟩

end JsProof.Test262.FunctionNameBinding
