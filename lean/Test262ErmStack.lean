import Test262ErmStackRead
import Test262IntrinsicTypeRules
import Test262ConstantProbe

/-!
ECMAScript draft §§27.3.2.1 and 27.4.2.1. Read the actual constructor and prototype before proving the pinned helper's own descriptor, attempted write and deletion outcomes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmStack
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family)
open GeneratorMeta (key ascii str)

open ResourceStack (initial load calls callable)

def approved (p : Program) : Bool :=
  let k := p.family
  let h := initial k
  decide (load k h 2 k.name = some (.object 3) ∧
    IntrinsicType.typeOf (callable h) (.object 3) = .primitive (.text p.typeText) ∧
    load k h 3 "prototype" = some (.object 4) ∧ p.writable = false ∧
    p.enumerable = false ∧ p.configurable = false)

def Frozen (k : Family) :=
  Constants.FrozenProbe (calls k) (initial k) 3 (key "prototype")
    (.object 4) (str "unlikelyValue")

theorem immutable (k : Family) : Frozen k := by
  apply Constants.frozen_probe (o := ResourceStack.ctor 4)
  · cases k <;> rfl
  · rfl
  · intro h; cases h

def Runs (p : Program) :=
  let k := p.family
  let h := initial k
  ResourceStack.Reads k h 2 k.name (.object 3) ∧
    IntrinsicType.typeOf (callable h) (.object 3) = .primitive (.text p.typeText) ∧
    ResourceStack.Reads k h 3 "prototype" (.object 4) ∧ p.writable = false ∧
    p.enumerable = false ∧ p.configurable = false ∧ Frozen k

theorem approved_iff {p : Program} : approved p = true ↔ Runs p := by
  unfold approved Runs
  dsimp only
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,c,d,e,f⟩
    exact ⟨ResourceStack.load_iff.mp a,b,ResourceStack.load_iff.mp c,d,e,f,immutable _⟩
  · rintro ⟨a,b,c,d,e,f,_⟩
    exact ⟨ResourceStack.load_iff.mpr a,b,ResourceStack.load_iff.mpr c,d,e,f⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.ErmStack
