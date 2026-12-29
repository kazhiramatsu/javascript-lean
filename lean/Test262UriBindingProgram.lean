import Test262UriBindingHeap

/-!
The failure branches test the actual post-state. The pinned helper passes a fourth argument, checks a non-writable descriptor, tries Infinity once, rereads one and skips its restore path. The helper runs in its own Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriBinding
open JsProof.Values JsProof.Objects
open GeneratorMeta (World Store hidden fn key poisonCall unpack repack)


inductive Form where
  | lengthLoop | deletion | readonly | arity | globalLoop | prototype | construction
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  kind : Native
  form : Form
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.helper (p : Program) := decide (p.form = .readonly)

def Checks (p : Program) : Prop :=
  let k := p.kind
  let h := (initial k).heap
  match p.form with
  | .lengthLoop => Search h 3 (.string length) 1 (some ⟨3,fixed⟩) ∧
      fixed.enumerable = false ∧ ∀ act, ForIn.Walk (ForIn.guarded length act) h (ForIn.start 3) [] h
  | .globalLoop => Search h 2 (.string k.text) 1 (some ⟨2,binding⟩) ∧
      binding.enumerable = false ∧ ∀ act, ForIn.Walk (ForIn.guarded k.text act) h (ForIn.start 2) [] h
  | .deletion => Search h 3 (.string length) 1 (some ⟨3,fixed⟩) ∧
      ∃ t o, Properties.delete h 3 (key "length") = some (.normal true,t) ∧
        t.node 3 = some o ∧ o.own (key "length") = none ∧
        Search t 3 (.string length) 2 (some ⟨1,.data zero false false true⟩) ∧
        Get poisonCall t 3 (key "length") (.object 3) 3 (.normal zero,t)
  | .readonly => Get poisonCall h 3 (key "length") (.object 3) 3 (.normal one,h) ∧
      Search h 3 (.string length) 1 (some ⟨3,.data one false false true⟩) ∧
      Set poisonCall h 3 (key "length") infinity (.object 3) 1 (.normal false,h) ∧
      Get poisonCall h 3 (key "length") (.object 3) 3 (.normal one,h) ∧
      Properties.same one infinity = false ∧ Properties.same one one = true
  | .arity => Get poisonCall h 3 (key "length") (.object 3) 3 (.normal one,h)
  | .prototype => Get poisonCall h 3 (key "prototype") (.object 3) 3 (.normal .undef,h)
  | .construction => (∀ n, GlobalConstructor.EvaluateNew .functionOnly .none n .typeError n) ∧
      (initial k).instanceTest (.object 6) 4 = some true

theorem checked (p : Program) : Checks p := by
  obtain ⟨k,f⟩ := p
  have h := properties k
  have sig := signature k
  cases f
  · exact ⟨h.lengthOwn,rfl,fun act => (stable k act).2⟩
  · exact ⟨h.lengthOwn,h.afterDelete⟩
  · exact ⟨h.lengthGet,h.lengthOwn,h.readonly,h.lengthGet,h.unchanged,rfl⟩
  · exact h.lengthGet
  · exact ⟨sig.property,rfl,fun act => (stable k act).1⟩
  · exact sig.prototype
  · exact ⟨sig.new,sig.catches⟩

def approved (helper : Bool) (p : Program) := decide (p.helper = helper)

structure Runs (helper : Bool) (p : Program) : Prop where
  helperChoice : p.helper = helper
  signature : Signature p.kind
  checks : Checks p

theorem approved_iff : approved helper p = true ↔ Runs helper p := by
  rw [approved,decide_eq_true_eq]
  exact ⟨fun ok => ⟨ok,signature p.kind,checked p⟩,fun ok => ok.helperChoice⟩

end JsProof.Test262.UriBinding
