import Test262FunctionProxyMetadataFrame

/-! A failed assertion inside a trap is abrupt. A successful descriptor result is a fresh object subject to conversion and proxy invariants. The two Get calls may return values different from the descriptor's value. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionProxyMetadata
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.BoundMetadata (Slot)
open BoundProperties (lengthKey nameKey)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

def rejected {A} (h : History) : Outcome (List Event) A :=
  let (e,t) := h.allocate {}
  (.throwValue (.object e),t)

def describe (p : Traps) (h : History) (f self target : Nat) (k : Key) :
    Outcome (List Event) Proxies.Report :=
  if f = 8 ∧ self = 7 ∧ target = 6 ∧ k = lengthKey then
    let t := record h .describe
    if Test262.Properties.same (.primitive (.text p.expectedKey)) (.primitive (.text (ascii "length"))) then
      let (i,u) := t.allocate (FunctionSurface.attributes 0 (.primitive p.report) (some true))
      (.normal (.delayed i),u)
    else rejected t
  else (.typeError,h)

def trapRead (p : Traps) (h : History) (f self target : Nat) (k : Key) (receiver : V) :
    Outcome (List Event) V :=
  if f = 9 ∧ self = 7 ∧ target = 6 ∧ receiver = (.object 10) then
    if k = lengthKey then (.normal (.primitive p.length),record h .readLength)
    else if k = nameKey then (.normal (.primitive p.name),record h .readName)
    else rejected h
  else (.typeError,h)

def api (p : Traps) : Proxies.Hooks (List Event) :=
  {Proxies.inert with
    link := proxies
    lookup := choose
    own := describe p
    complete := convert
    read := trapRead p}

def operations (p : Traps) : BoundTransport.Ops (List Event) :=
  ⟨prototype,api p,noCall⟩

end JsProof.Test262.FunctionProxyMetadata
