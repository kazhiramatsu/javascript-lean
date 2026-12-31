import Test262FunctionBuiltinPrototypeRead

/-! The expected operands are compared against the projected heap,
without treating a missing inherited property as an undefined own slot. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBuiltinPrototype
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Properties (Method Table intrinsicArity standard)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open Values (Number)

def lookupValue (undef : Bool) : V := if undef then .undef else .primitive .null

def accepts (e : Expectations) (h : Store) (i : ObjectId) :=
  decide (FunctionSurface.own h i link = some e.own ∧
    FunctionSurface.read h i link = some (lookupValue e.prop))

def Confirmed (e : Expectations) (h : Store) (i : ObjectId) :=
  (∃ o, h.node i = some o ∧ (o.own link).isSome = e.own) ∧
  Get FunctionSurface.call h i link (.object i) 4 (.normal (lookupValue e.prop),h)

theorem confirmed {e h i} (ok : accepts e h i = true) : Confirmed e h i :=
  let valid := of_decide_eq_true ok
  ⟨FunctionSurface.own_at valid.1,FunctionSurface.read_get valid.2⟩

def classify (t : Tag) := if t.proto = 1 then ascii "function" else ascii "object"

def Types.expected (e : Types) (t : Tag) := if t = .function then e.callable else e.other

def constructor (e : Types) (t : Tag) := decide (classify t = e.expected t)

def Checked (e : Types) (t : Tag) :=
  RoundTrip t ∧ classify t = e.expected t

theorem constructors_ok {e} (ok : constructors.all (constructor e) = true) :
    Visits constructors (Checked e) :=
  visits (by decide) fun t hit => ⟨roundtrip t,of_decide_eq_true (all_found ok _ hit)⟩

def asserts (e : Expectations) (m : Method) := accepts e (chain m) 4

theorem globals_ok {e} (ok : globals.all (asserts e) = true) :
    Visits globals (fun m => Intrinsic m ∧ Confirmed e (chain m) 4) :=
  visits (by decide) fun m hit => ⟨listed m hit,confirmed (all_found ok _ hit)⟩

end JsProof.Test262.FunctionBuiltinPrototype
