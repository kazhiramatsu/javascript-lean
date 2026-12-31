import Test262SmClassBoundConstruct
import Test262SmClassBoundCall
import Test262SmClassBoundSpread
import Test262SmMethodLiteralGenerate

/-!
The bound prefix survives a complete inner loop. Each invocation sees both dense prefixes after their respective pushes. Projection forgets unreachable iterator results and receiver identities between calls. No value consumed by the source depends on those identities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassBound
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

open SmIntrinsicError (Ready Checked next)

open SmTargetCall (Rounds)
open SmMethodLiteral.Generated (rounds)

def Inner (args : List V) (j : Nat) (o t : Object) :=
  Added j o t ∧ BoundClass.Used args (prefixValues (j+1))

def Outer (m i : Nat) (o t : Object) :=
  Added i o t ∧ BoundClass.Installed (prefixValues (i+1)) ∧
    Rounds m (Inner (prefixValues (i+1))) 0 m (ramp 0) (ramp m)

def Grid (n m : Nat) := Rounds n (Outer m) 0 n (ramp 0) (ramp n)

theorem grid {n m} (outer : n ≤ Arrays.maxLength) (inner : m ≤ Arrays.maxLength) :
    Grid n m := by
  refine rounds ramp n outer ?_
  intro i lt
  refine ⟨added (Nat.lt_of_lt_of_le lt outer),BoundClass.installs _,
    rounds ramp m inner ?_⟩
  intro j prev
  exact ⟨added (Nat.lt_of_lt_of_le prev inner),BoundClass.used _ _⟩

theorem final_args {n m} (done : Grid n m) (outer : 0 < n) (inner : 0 < m) :
    BoundClass.Used (prefixValues n) (prefixValues m) := by
  obtain ⟨i,_,eq,_,_,loop⟩ := SmTargetCall.Rounds.last done outer
  obtain ⟨j,_,last,_,used⟩ := loop.last inner
  rw [eq,last] at used
  exact used

def valid (n : Nat) := 0 < n ∧ n ≤ Arrays.maxLength
def approved (p : Program) := calls p && decide (0 < p.outer ∧ p.outer ≤ Arrays.maxLength) &&
  decide (0 < p.inner ∧ p.inner ≤ Arrays.maxLength)

structure Runs (p : Program) : Prop where
  dynamic : Calls p
  outer : valid p.outer
  inner : valid p.inner
  iteration : Grid p.outer p.inner

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true_iff,Bool.and_eq_true_iff,calls_iff,decide_eq_true_eq,
    decide_eq_true_eq]
  exact ⟨fun ⟨⟨a,x⟩,y⟩ => ⟨a,x,y,grid x.2 y.2⟩,fun r => ⟨⟨r.dynamic,r.outer⟩,r.inner⟩⟩

theorem Runs.each {p} (r : Runs p) {i j : Nat} (outer : i < p.outer) (inner : j < p.inner) :
    Added i (ramp i) (ramp (i+1)) ∧ Added j (ramp j) (ramp (j+1)) ∧
    BoundClass.Used (prefixValues (i+1)) (prefixValues (j+1)) :=
  ⟨added (Nat.lt_of_lt_of_le outer r.outer.2),added (Nat.lt_of_lt_of_le inner r.inner.2),
    BoundClass.used _ _⟩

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

end JsProof.Test262.SmClassBound
