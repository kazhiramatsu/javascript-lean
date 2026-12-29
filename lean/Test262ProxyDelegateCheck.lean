import Test262ProxyDelegateConstruct
import Test262ProxyDelegateGenerator

/-!
The outer and inner handler lookups must reach the underlying
function with no selected trap. The script must then evaluate all
calls and comparisons in order, including inherited accessors.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyDelegate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden fn)
open Objects.Proxies
open Assign (indexKey lengthKey)
open ProxyForward (Entry initial objectProto functionProto arrayProto callId targetId handlerId
  innerId outerOwner outerId contextId otherId resultId plain links inert invokes
  readThrough getThrough)
open ClassDefinition (Callable Constructible)

def Program.realm (p : Program) : Memory :=
  match p.operation with
  | .own x .. => ownRealm p.entry x
  | .bound x _ _ y _ => boundRealm p.entry x y
  | .generator x _ => generatorRealm p.entry x
  | .construct creator .. => creator.setup p.entry

def Program.method (p : Program) :=
  match p.operation with
  | .construct .. => "construct"
  | _ => "apply"

def Program.execute (p : Program) : Option (List V) :=
  match p.operation with
  | .own _ yes no => ownership p.realm yes no
  | .bound _ a b _ c => totals p.realm a b c
  | .generator _ a => gather p.realm a p.expected.length
  | .construct creator xs ys => creation creator p.realm xs ys p.expected.length

def verify (arrays : Bool) (p : Program) :=
  decide (p.arrays = arrays) && start p.realm p.method &&
    decide (p.execute = some p.expected)

def Passed (arrays : Bool) (p : Program) :=
  p.arrays = arrays ∧ Reached p.realm p.method ∧ p.execute = some p.expected

theorem verified {arrays p} (ok : verify arrays p = true) : Passed arrays p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨of_decide_eq_true ok.1.1,started ok.1.2,of_decide_eq_true ok.2⟩

theorem Passed.generated {p arrays x arg}
    (ok : Passed arrays p) (source : p.operation = .generator x arg) :
    ∃ g t out i, reflect startGen p.realm (.object contextId) [num arg] = some (.normal (.object g),t) ∧
      Iteration.ArrayFrom.Runs (consumer g) copyOps t .start out ∧
      out.status = .normal (.object i) ∧ completed out.heap.extra = true ∧
      dense out.heap i p.expected.length = some p.expected := by
  have checked := ok.2.2
  rw [Program.execute,source] at checked
  exact gathered checked

end JsProof.Test262.ProxyDelegate
