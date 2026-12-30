import Test262SmArraySubclassRead

/-!
Two observations traverse n and n+1 elements respectively. No host assumption about a particular array layout or storage optimization is needed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmArraySubclass
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

open SmTargetCall (target same loopHead counter Rounds)
open CallTarget (Frame getNewTarget)

open Proxies
open GeneratorMeta (fn hidden link)
open Assign (lengthKey indexKey)

open SmArrayTarget (image create create_ok)
open Objects.Iteration
open SmSuperDispatch (Invoked)


def expected (child : Bool) : V := .object (if child then 10 else 4)
def value (p : Program) : V := .primitive (.text p.label)

def approved (p : Program) :=
  decide (0 < p.iterations ∧ p.iterations < Arrays.maxLength) &&
    Properties.same (.object 10) (expected p.own)

structure Complete (p : Program) (h t u w : Store) : Prop where
  heritage : TargetSuper.extendsFrom SmArrayTarget.start 8 4
  created : SmSuperSpread.array (subclass p.ctor) [] = some (12,initial p.ctor)
  pushes : Rounds p.iterations Action 0 p.iterations (initial p.ctor) h
  before : Live p.ctor none h p.iterations
  first : Observed h p.iterations t
  tag : Tagged h (value p)
  last : Action p.iterations (changed h (value p)) u
  after : Live p.ctor (some (value p)) u (p.iterations+1)
  field : Get deny u 13 SmArraySubclass.field (.object 13) 1 (.normal (value p),u)
  second : Observed u (p.iterations+1) w

def Runs (p : Program) :=
  (0 < p.iterations ∧ p.iterations < Arrays.maxLength) ∧ p.own = true ∧
    ∃ h t u w, Complete p h t u w

theorem compare_iff {b : Bool} : Properties.same (.object 10) (expected b) = true ↔ b = true := by
  cases b <;> exact Iff.rfl

theorem approved_iff {p : Program} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true_iff,decide_eq_true_iff,compare_iff]
  constructor
  · rintro ⟨⟨pos,small⟩,own⟩
    obtain ⟨h,rounds,before⟩ := fill p.ctor p.iterations (Nat.le_of_lt small)
    obtain ⟨t,first⟩ := before.observed
    obtain ⟨tag,u,last,after,kept⟩ := edited before pos small (value p)
    obtain ⟨w,second⟩ := after.observed
    have start := created p.ctor
    exact ⟨⟨pos,small⟩,own,h,t,u,w,start.1,start.2.2.2.2,
      rounds,before,first,tag,last,after,kept,second⟩
  · exact fun ok => ⟨ok.1,ok.2.1⟩

theorem wrong_parent {p : Program} (notChild : p.own = false) (pos : 0 < p.iterations)
    (small : p.iterations < Arrays.maxLength) :
    ∃ h, Rounds p.iterations Action 0 p.iterations (initial p.ctor) h ∧
      Check (arena h) 0 ∧
      let u := (liveStep (arena h) 0).2.heap
      ∀ r, Lineage.objectGet r u (.object 13) = some (.normal (.object 10),u) ∧
        Get deny u 8 (key "prototype") (.object 8) 1 (.normal (expected p.own),u) ∧
        Properties.same (.object 10) (expected p.own) = false := by
  obtain ⟨h,steps,⟨⟨o,r⟩,_⟩⟩ := fill p.ctor _ (Nat.le_of_lt small)
  obtain ⟨hit,after⟩ := (r.allocated SmSuperSpread.iterator).check pos
  refine ⟨h,steps,hit,?_⟩
  intro u env
  rw [notChild]
  exact ⟨(hit.checked env).1,⟨_,.own after.stable.base rfl,.data⟩,rfl⟩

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

end JsProof.Test262.SmArraySubclass
