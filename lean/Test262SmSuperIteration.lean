import Test262SmSuperIterationValues

/-!
Check all four operands. Every loop write has the same effect in both script modes, including the object literal's method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperIteration
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open SmSuperSpread (cls)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)

open SmSuperAccess (constant)


open SmSuperDelete (Finds Finished receiver enter Seen stack)

open SmSuperAccess (hooks)
open AsyncActivation (bindThis)

open SmSuperAbsent (Caught caught issue after methodObject)

open SmSuperDispatch (number)
open Objects.Iteration

def approved (p : Program) :=
  HarnessSelf.equal (str "prop2") (.primitive (.text p.lastKey)) &&
  HarnessSelf.equal (num 2) (num p.keysCount) &&
  HarnessSelf.equal (num p.second) (num p.lastValue) &&
  HarnessSelf.equal (num 2) (num p.valuesCount)

structure Runs (p : Program) : Prop where
  keys : Keys.Trace p
  order : str "prop2" = .primitive (.text p.lastKey)
  hits : num 2 = num p.keysCount
  values : Items.Trace p
  final : num p.second = num p.lastValue
  visits : num 2 = num p.valuesCount

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro ok
    obtain ⟨h,d⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨h,c⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨Keys.ran _,(HarnessSelf.same_iff ..).mp a,(HarnessSelf.same_iff ..).mp b,
      Items.ran _,(HarnessSelf.same_iff ..).mp c,(HarnessSelf.same_iff ..).mp d⟩
  · intro r
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨(HarnessSelf.same_iff ..).mpr r.order,(HarnessSelf.same_iff ..).mpr r.hits⟩,
      (HarnessSelf.same_iff ..).mpr r.final⟩,(HarnessSelf.same_iff ..).mpr r.visits⟩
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

end JsProof.Test262.SmSuperIteration
