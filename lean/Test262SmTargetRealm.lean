import Test262SmTargetRealmRounds

/-!
Cross-realm construction for an indirect eval of a closed function that compares new.target to its actual parameter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetRealm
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

open FunctionNew (ordinary ordinaryFunction ordinaryPrototype)

open EvalOtherRealm (Realm)

def safe (k : Key) :=
  decide ((ordinaryPrototype 7).own k = none) && decide (FunctionNew.root.own k = none)

theorem safe_iff {k} : safe k = true ↔ Safe k := by
  rw [safe,Bool.and_eq_true_iff,decide_eq_true_iff,decide_eq_true_iff];rfl

def approved (p : Program) := (decide (0 < p.count) && decide (p.count ≤ 2^53)) &&
  (decide (decode p.code = some p.keyName) &&
   (safe (key p.keyName) && decide (p.supplied = p.expected)))

def Runs (p : Program) :=
  (0 < p.count ∧ p.count ≤ 2^53) ∧ (∀ strict, ForeignCall strict p.code p.keyName) ∧
  Safe (key p.keyName) ∧ ∃ t, Rounds p.count (Visit p) 0 p.count created t ∧ Active t

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true_iff,Bool.and_eq_true_iff,decide_eq_true_iff,decide_eq_true_iff,
    Bool.and_eq_true_iff,decide_eq_true_iff,Bool.and_eq_true_iff,safe_iff,decide_eq_true_iff]
  constructor
  · rintro ⟨⟨n,limit⟩,decoded,clean,yes⟩
    exact ⟨⟨n,limit⟩,fun _ => foreign_iff.mp decoded,clean,repeated limit clean yes⟩
  · rintro ⟨⟨n,limit⟩,decode,clean,t,ran,_⟩
    obtain ⟨_,_,_,done⟩ := ran.last n
    exact ⟨⟨n,limit⟩,foreign_iff.mpr (decode false),clean,done.agrees⟩

theorem Runs.last {p} (ok : Runs p) :
    ∃ t h : Store, t.nodes.length = created.nodes.length + p.count ∧ h.node h.nodes.length = none ∧
      t.node h.nodes.length = some (cell.put (key p.keyName) (.fresh (flag p.expected))) ∧
      Get deny t h.nodes.length (key p.keyName) (.object h.nodes.length) 1
        (.normal (flag p.expected),t) := by
  obtain ⟨⟨positive,_⟩,_,_,t,ran,_⟩ := ok
  obtain ⟨_,h,_,last⟩ := ran.last positive
  exact ⟨t,h,visits_count ran,h.allocate_fresh cell,by rw [last.next];exact installed ..,last.tested⟩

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

end JsProof.Test262.SmTargetRealm
