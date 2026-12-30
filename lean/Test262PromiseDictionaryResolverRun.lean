import Test262PromiseDictionaryResolverGetter
import Test262PromiseDictionaryResolverReturned

/-!
Count calls on the actual selected functions. Static accessor counts are observed synchronously; native reactions must also drain without leaving an unhandled rejection. The custom thenable case acquires no native promise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryResolver
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionaryNative (Input)
def same (a b : Nat) := Properties.same (num a) (num b)
def watch : PromiseDictionaryNative.Observer := fun _ _ => false

def verify (p : Program) : Bool :=
  match p.site with
  | .native trial =>
    (assemble trial).any fun pair =>
      same p.a (count pair.2 accessor) && same p.b (count pair.2 cached) &&
      PromiseDictionaryNative.verify p.op pair.1 false watch
  | .custom replacement =>
    (Returned.run p.op replacement).any fun log =>
      same p.a (count log 13) && same p.b (count log 14)

def Passed (p : Program) : Prop :=
  match p.site with
  | .native trial =>
    ∃ x, assemble trial = some (x,readings trial) ∧
      same p.a 1 = true ∧ same p.b 2 = true ∧
      PromiseDictionaryNative.Passed p.op x false watch
  | .custom replacement =>
    let trace := Returned.order p.op replacement
    Returned.run p.op replacement = some trace ∧
      same p.a (count trace 13) = true ∧ same p.b (count trace 14) = true ∧
      ∃ t, PromiseDictionaryLedger.Played p.op
        (PromiseDictionaryLedger.begin Returned.initial.heap) [.add (key "key"),.close]
        [.silent,.silent] t ∧ t.remaining = 1 ∧ t.scanning = false

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  unfold Passed
  cases site : p.site with
  | native trial =>
    obtain ⟨x,read,_⟩ := getter_order trial
    simp only [verify,site,read,Option.any_some,Bool.and_eq_true,Bool.and_eq_true] at ok
    obtain ⟨⟨getter,invoke⟩,jobs⟩ := ok
    rw [(timing trial).1] at getter
    rw [(timing trial).2.1] at invoke
    exact ⟨x,read,getter,invoke,PromiseDictionaryNative.verified jobs⟩
  | custom replacement =>
    have plays := Returned.invoked p.op replacement
    simp only [verify,site,plays,Option.any_some,Bool.and_eq_true] at ok
    exact ⟨plays,ok.1,ok.2,Returned.no_callback p.op⟩
end JsProof.Test262.PromiseDictionaryResolver
