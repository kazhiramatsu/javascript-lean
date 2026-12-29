import Test262GlobalConstructorNew
import Test262BufferSurfaceDescriptor
import ObjectForInHidden

/-!
ECMA-262 2025 §§19.2 and 21.1. The global property, method, prototype inspection and native entry are independent of all assertion arguments. The TypeError constructor, prototype and caught instance are identities 4–6 in the projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericBinding
open JsProof.Values JsProof.Objects
open GeneratorMeta (World Store hidden fn key poisonCall unpack repack)

inductive Native where
  | finite | nan | float | integer
  deriving Repr, DecidableEq, Lean.ToExpr

def Native.name : Native → String
  | .finite => "isFinite"
  | .nan => "isNaN"
  | .float => "parseFloat"
  | .integer => "parseInt"

def Native.length : Native → Nat
  | .integer => 2
  | _ => 1

def Native.text (k : Native) : Text := (JsProof.bytes k.name).map Char.toNat

def binding := Descriptor.data (.object 3) true false true
def initial (k : Native) : World :=
  {helpers := .property
   slots := [(2,.plain),(3,.builtIn),(4,.ctor),(5,.plain),(6,.plain)]
   heap := ⟨[{},fn 0 "" 0,
     {prototype := some 0,properties := [(key k.name,binding)]},
     fn 1 k.name k.length,
     fn 1 "TypeError" 1 [hidden "prototype" (.object 5) false false],
     {prototype := some 0},{prototype := some 5}],()⟩}

variable {k : Native}

structure Signature (k : Native) : Prop where
  standard : Properties.intrinsicArity k.name = some k.length
  lookup : GlobalConstructor.lookup k.name = some .functionOnly
  property : Search (initial k).heap 2 (.string k.text) 1 (some ⟨2,binding⟩)
  get : Get poisonCall (initial k).heap 2 (key k.name) (.object 2) 1
    (.normal (.object 3),(initial k).heap)
  callable : ((initial k).role 3).callable = true
  own : ∃ f, (initial k).heap.node 3 = some f ∧ f.own (key "prototype") = none
  prototype : Get poisonCall (initial k).heap 3 (key "prototype") (.object 3) 3
    (.normal .undef,(initial k).heap)
  constructible : ((initial k).role 3).constructible = false
  new : ∀ n, GlobalConstructor.EvaluateNew .functionOnly .none n .typeError n
  catches : (initial k).instanceTest (.object 6) 4 = some true

theorem signature (k : Native) : Signature k := by
  refine ⟨?_,?_,search_iff.mpr ?_,get_iff.mpr ?_,rfl,
    ⟨fn 1 k.name k.length,rfl,?_⟩,get_iff.mpr ?_,rfl,
    fun n => .rejects (GlobalConstructor.values .none n) rfl,?_⟩ <;> cases k <;> rfl

/-- Even unrelated own keys and inherited shadows cannot emit a hidden
own name. The guarded write to result can therefore never be performed.
The changing value of p does not affect any name or attribute. -/
theorem guarded {S} {h t : Heap S} {id : ObjectId} {names : List Text}
    (owned : Search h id (.string s) fuel (some ⟨id,d⟩)) (quiet : d.enumerable = false)
    (walk : ForIn.Walk ForIn.still h (ForIn.start id) names t) :
    s ∉ names ∧ ∀ action, ForIn.Walk (ForIn.guarded s action) h (ForIn.start id) names h := by
  obtain ⟨o,node,own⟩ := owned.owner
  exact walk.hidden node own quiet

theorem projected (k : Native) :
    ForIn.run ForIn.still 24 (initial k).heap (ForIn.start 2) = some ([],(initial k).heap) := by
  cases k <;> rfl

theorem stable (k : Native) (act : Store → Option Store) :
    ForIn.Walk (ForIn.guarded k.text act) (initial k).heap (ForIn.start 2) [] (initial k).heap :=
  (guarded (signature k).property rfl (ForIn.sound (projected k))).2 act

end JsProof.Test262.NumericBinding
