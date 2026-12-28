import Test262AnnexLabelGlobal

/-!
Chain-local duplicate labels are forbidden. Reuse by a later statement is permitted. Semantic preservation and function installation hold uniformly for all label lists and discharge the evaluation component of each checked program.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexLabel
open BlockAbrupt (follow)
open GeneratorMeta (unpack repack)

structure Program where
  namesG : List String
  namesF : List String
  deriving Lean.ToExpr

def vars (p : Program) := top (nest "g" p.namesG) ++ top (nest "f" p.namesF)

def execute (p : Program) : Option (Objects.Value × Realm) := do
  let s ← instantiate (vars p) {}
  let (.normal value,t) ← follow (evaluate (nest "g" p.namesG) [])
      (evaluate (V := Objects.Value) (nest "f" p.namesF) []) s | none
  pure (value.getD .undef,t)

theorem executed (p) : execute p = some (.undef,ready) := by
  have varsOK : vars p = ["g","f"] := by rw [vars,hoisted,hoisted];rfl
  refine repack (instantiate_iff.mpr (show Instantiated (vars p) {} ready by
    rw [varsOK];exact installed)) ?_
  exact repack (sequenced ..) rfl

def check (p : Program) := unique p.namesG && unique p.namesF

structure Observed (p : Program) : Prop where
  localG : p.namesG.Nodup
  localF : p.namesF.Nodup
  declared : Instantiated (vars p) {} ready
  completed : execute p = some (.undef,ready)
  globalG : Bound ready "g" (base+1) base
  globalF : Bound ready "f" (base+3) (base+2)
  functions : base+1 ≠ base+3
  prototypes : base ≠ base+2

theorem check_iff {p} : check p = true ↔ Observed p := by
  rw [check,Bool.and_eq_true,unique_iff,unique_iff]
  constructor
  · intro ok
    obtain ⟨g,f,ne,np⟩ := metadata
    refine ⟨ok.1,ok.2,?_,executed p,g,f,ne,np⟩
    rw [vars,hoisted,hoisted]
    exact installed
  · exact fun ok => ⟨ok.localG,ok.localF⟩

end JsProof.Test262.AnnexLabel
