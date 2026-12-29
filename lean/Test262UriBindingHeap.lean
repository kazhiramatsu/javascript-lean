import Test262NumericBinding

/-!
ECMA-262 2025 §19.2.6. The URI functions share a callable built-in layout, the inherited zero arity of Function.prototype and the non-constructor rejection path. The local heap projects out unrelated globals.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriBinding
open JsProof.Values JsProof.Objects
open GeneratorMeta (World Store hidden fn key poisonCall unpack repack)

inductive Native where
  | decode | decodePart | encode | encodePart
  deriving Repr, DecidableEq, Lean.ToExpr

def Native.name : Native → String
  | .decode => "decodeURI"
  | .decodePart => "decodeURIComponent"
  | .encode => "encodeURI"
  | .encodePart => "encodeURIComponent"

def Native.length (_ : Native) := 1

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

def one : Objects.Value := .primitive (.number (.ofNat 1))
def zero : Objects.Value := .primitive (.number (.ofNat 0))
def infinity : Objects.Value := .primitive (.number .posInfinity)
def length : Text := [108,101,110,103,116,104]
def fixed : Descriptor := .data one false false true

structure PropertiesOf (k : Native) : Prop where
  lengthOwn : Search (initial k).heap 3 (.string length) 1 (some ⟨3,fixed⟩)
  lengthGet : Get poisonCall (initial k).heap 3 (key "length") (.object 3) 3
    (.normal one,(initial k).heap)
  readonly : Set poisonCall (initial k).heap 3 (key "length") infinity (.object 3) 1
    (.normal false,(initial k).heap)
  unchanged : Properties.same one infinity = false
  afterDelete : ∃ t o,
    Properties.delete (initial k).heap 3 (key "length") = some (.normal true,t) ∧
    t.node 3 = some o ∧ o.own (key "length") = none ∧
    Search t 3 (.string length) 2 (some ⟨1,.data zero false false true⟩) ∧
    Get poisonCall t 3 (key "length") (.object 3) 3 (.normal zero,t)
  projected : ForIn.run ForIn.still 24 (initial k).heap (ForIn.start 2) = some ([],(initial k).heap)
  localLoop : ForIn.run ForIn.still 24 (initial k).heap (ForIn.start 3) = some ([],(initial k).heap)

theorem properties (k : Native) : PropertiesOf k := by
  let o := (fn 1 k.name 1).erase (key "length")
  let h := (initial k).heap.setNode 3 o
  refine ⟨search_iff.mpr ?_,get_iff.mpr ?_,set_iff.mpr ?_,?_,
    ⟨h,o,?_,?_,?_,search_iff.mpr ?_,get_iff.mpr ?_⟩,?_,?_⟩ <;> cases k <;> rfl

theorem stable (k : Native) (act : Store → Option Store) :
    ForIn.Walk (ForIn.guarded k.text act) (initial k).heap (ForIn.start 2) [] (initial k).heap ∧
    ForIn.Walk (ForIn.guarded length act) (initial k).heap (ForIn.start 3) [] (initial k).heap :=
  ⟨(NumericBinding.guarded (signature k).property rfl (ForIn.sound (properties k).projected)).2 act,
   (NumericBinding.guarded (properties k).lengthOwn rfl (ForIn.sound (properties k).localLoop)).2 act⟩

end JsProof.Test262.UriBinding
