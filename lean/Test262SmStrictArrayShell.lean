import Test262SmStrictSyntaxCompile
import Test262GeneratorMetaEval

/-!
Pinned strict-shell.js behavior predicates. The strict request is evaluated first and can short-circuit the lenient one. Type errors are only successful after same-realm prototype lookup and the ordinary instanceof check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictBehavior
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmStrictSyntax (Store Ready Caught initial ready next)

inductive Want where
  | returns (x : V) | raises
  deriving Repr, Lean.ToExpr

def Want.test : Want → Objects.Completion V → Bool
  | .returns v,.normal w => GeneratorMeta.strict w v
  | .raises,.typeError => true
  | _,_ => false

def Want.failed : Want → Bool
  | .raises => true
  | _ => false

theorem thrown {p c} (hit : Want.test p c = true) :
    p.failed = true ↔ c = .typeError := by
  cases p <;> cases c <;> first
  | exact ⟨fun _ => rfl,fun _ => rfl⟩
  | constructor <;> intro h <;> cases h <;> cases hit

structure Row where
  source : Text
  lenient : Want
  strict : Want
  deriving Repr, Lean.ToExpr

structure Request where
  code : Text
  goal : Want

def Row.tight (r : Row) : Request := ⟨SmStrictSyntax.directive ++ r.source,r.strict⟩
def Row.loose (r : Row) : Request := ⟨r.source,r.lenient⟩

def arg : Tokens → Option (V × Tokens)
  | ⟨.number n,_⟩::t => some (num n,t)
  | ⟨.word "true",_⟩::t => some (flag true,t)
  | ⟨.word "false",_⟩::t => some (flag false,t)
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | ⟨.str s,_⟩::t => some (.primitive (.text s),t)
  | _ => none

def expectation : Tokens → Option (Want × Tokens)
  | ⟨.word "raisesException",_⟩::t => do pure (.raises,← take [.lp,.word "TypeError",.rp] t)
  | ⟨.word "returns",_⟩::t => do
    let (v,t) ← arg (← take [.lp] t)
    pure (.returns v,← take [.rp] t)
  | _ => none

def row (ts : Tokens) : Option (Row × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "testLenientAndStrict",.lp] ts
  let (s,t) ← textToken t
  let (a,t) ← expectation (← take [.comma] t)
  let (b,t) ← expectation (← take [.comma] t)
  pure (⟨s,a,b⟩,← finish (← take [.rp,.comma,.word "true",.rp] t))

-- In this projection slot 2 denotes the distinct TypeError constructor
-- supplied to raisesException and slot 1 its prototype. The same generic
-- descriptor layout as the SyntaxError helper is sufficient.
def has : HasInstance.Ops Unit where
  callable _ i := i == 2
  target _ _ := none
  delegate _ _ _ := none
  prototype h i := Objects.get SmStrictSyntax.calls h i (key "prototype") (.object i) 1
  walk h v p := HasInstance.follow SmStrictSyntax.parent p 1 h v

def TypeChecked (h t : Store) :=
  Caught h t ∧ HasInstance.ResultOf has t (.object 2) (.object h.nodes.length) (.normal true,t)

theorem caught {h t} (checked : Caught h t) : TypeChecked h t := by
  refine ⟨checked,?_⟩
  change ∃ first, _ ∧ HasInstance.Continued has h.nodes.length first (.normal true,t)
  refine ⟨_,get_iff.mp checked.descriptor,.walked ?_⟩
  change HasInstance.follow SmStrictSyntax.parent 1 1 t h.nodes.length = _
  have step : SmStrictSyntax.parent t h.nodes.length = some (.normal (some 1),t) := by
    unfold SmStrictSyntax.parent
    rw [checked.error]; rfl
  rw [HasInstance.follow,step]; rfl

abbrev Probe := Request → Option Bool

def test (probe : Probe) (r : Row) : Option Bool := do
  if ← probe r.tight then probe r.loose else pure false

theorem both {probe r} :
    test probe r = some true ↔ probe r.tight = some true ∧ probe r.loose = some true := by
  constructor
  · intro h
    obtain ⟨a,first,rest⟩ := unpack h
    cases a
    · cases rest
    · exact ⟨first,rest⟩
  · rintro ⟨a,b⟩;exact repack a b

def matchesBoth (probe : Probe) (r : Row) := match test probe r with
  | some true => true
  | _ => false

theorem matches_iff {probe r} :
    matchesBoth probe r = true ↔ probe r.tight = some true ∧ probe r.loose = some true := by
  rw [← both]
  unfold matchesBoth
  cases test probe r with
  | none => decide
  | some x => cases x <;> decide

inductive Seen : Want → Store → Store → Prop where
  | returned : Seen (.returns x) h h
  | threw : TypeChecked h t → Seen .raises h t

theorem observed {h} (ok : Ready h) (p : Want) : ∃ t, Seen p h t ∧ Ready t := by
  cases p with
  | returns v => exact ⟨h,.returned,ok⟩
  | raises => exact ⟨next h,.threw (caught ok.caught),ok.after⟩

theorem preserved (seen : Seen p h t) :
    t.nodes.length = h.nodes.length + (if p.failed then 1 else 0) ∧
      ∀ i o, h.node i = some o → t.node i = some o := by
  cases seen with
  | returned => exact ⟨rfl,fun _ _ ok => ok⟩
  | threw ok => exact ⟨ok.1.size,ok.1.older⟩

structure Pair (verified : Request → Prop) (r : Row) (h t : Store) : Prop where
  first : verified r.tight
  second : verified r.loose
  effects : ∃ u, Seen r.strict h u ∧ Seen r.lenient u t

theorem pair_iff {probe : Probe} {verified} (correct : ∀ q, probe q = some true ↔ verified q)
    (r : Row) (ok : Ready h) :
    matchesBoth probe r = true ↔ ∃ t, Pair verified r h t ∧ Ready t := by
  rw [matches_iff,correct,correct]
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨u,first,ok⟩ := observed ok r.strict
    obtain ⟨t,second,ok⟩ := observed ok r.lenient
    exact ⟨t,⟨a,b,u,first,second⟩,ok⟩
  · rintro ⟨t,run,_⟩;exact ⟨run.first,run.second⟩

end JsProof.Test262.SmStrictBehavior
