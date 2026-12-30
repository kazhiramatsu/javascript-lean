import Test262SmSuperRefusalProbe
import Test262SmSuperRefusalInherited

/-!
Tie the retained values to the expected operands using SameValue. In the inherited case only a sloppy Script reaches the final assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperRefusal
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

def comparisons (v w : Values3) :=
  HarnessSelf.equal (num v.first) (num w.first) &&
  HarnessSelf.equal (num v.second) (num w.second) &&
  HarnessSelf.equal .undef .undef &&
  HarnessSelf.equal (num v.fourth) (num w.fourth)

def Matches (v w : Values3) :=
  (num v.first = num w.first) ∧ (num v.second = num w.second) ∧ (num v.fourth = num w.fourth)

theorem comparisons_iff {v w} : comparisons v w = true ↔ Matches v w := by
  constructor
  · intro h
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨r,_⟩ := Bool.and_eq_true_iff.mp p
    obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp r
    exact ⟨(HarnessSelf.same_iff ..).mp s,(HarnessSelf.same_iff ..).mp t,(HarnessSelf.same_iff ..).mp q⟩
  · rintro ⟨h,i,j⟩
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨(HarnessSelf.same_iff ..).mpr h,(HarnessSelf.same_iff ..).mpr i⟩,rfl⟩,
      (HarnessSelf.same_iff ..).mpr j⟩

def approved (strict : Bool) : Program → Bool
  | .own _ p => comparisons p.initial p.expected
  | .inherited .. => !strict

def Runs (strict : Bool) : Program → Prop
  | .own x p => Own.Trace x p ∧ Matches p.initial p.expected
  | .inherited x i j => strict = false ∧ Inherited.Trace x i j

theorem approved_iff {strict p} : approved strict p = true ↔ Runs strict p := by
  cases p with
  | own x q => exact ⟨fun h => ⟨Own.run _ _,comparisons_iff.mp h⟩,fun h => comparisons_iff.mpr h.2⟩
  | inherited x i j =>
    cases strict with
    | false => exact ⟨fun _ => ⟨rfl,Inherited.run _ _ _⟩,fun _ => rfl⟩
    | true => exact ⟨fun h => (by cases h),fun h => (by cases h.1)⟩
def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs strict p

theorem verified {strict} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved strict p = true) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (loose : approved false p = true) (tight : approved true p = true) :
    ∀ m, Pass m (script m raw) := by
  intro m
  cases m
  · exact verified bind comment tokens parsed loose
  · exact verified bind comment tokens parsed tight

theorem Pass.replay {strict source} (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved strict p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmSuperRefusal
