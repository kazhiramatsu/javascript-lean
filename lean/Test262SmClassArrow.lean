import Test262SmClassArrowRun

/-!
The same closure remains reachable before and after initializing the derived constructor's receiver. The successful invocation returns the fresh base result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassArrow
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open Classes.Derived (State Env install intrinsic functionPrototype objectPrototype)

open SmClassEval (Activation Leaf execute rejectThis instanceObj create bound bindNow)
open Classes.Derived (lower)

def approved (p : Program) := separated p && check p

structure Runs (p : Program) : Prop where
  names : Distinct p
  stored : Saved p
  probe : Probed p
  invokes : Constructed p
  assertion : Compared p p.site
  same : Properties.same (.object (result p)) (.object (result p)) = true

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true_iff]
  constructor
  · rintro ⟨sep,_⟩
    have names := distinct_iff.mp sep
    have saved := prepared names
    exact ⟨names,saved,saved.before,saved.constructed,saved.compared,
      (Properties.same_iff _ _).mpr rfl⟩
  · intro ok
    exact ⟨distinct_iff.mpr ok.names,ok.stored.checks⟩

theorem Runs.same_closure {p} (run : Runs p) :
    let c := (reader p).1
    Live c (earlyState p) ∧ Live c (complete p) ∧
    (earlyState p).frame.self = none ∧ (complete p).frame.self = some (result p) ∧
    Invoked bindNow c (complete p) (.normal (.object (result p))) (read (complete p)) :=
  ⟨run.stored.linked,run.invokes.retained,run.stored.empty,run.invokes.boundThis,
    late run.invokes.retained run.stored.readerCode run.invokes.boundThis bindNow⟩

theorem Runs.result_shape {p} (run : Runs p) :
    let t := checked p
    t.frame.env.h.node (result p) = some (instanceObj (active p)) ∧
    t.errors = (active p).errors := by
  cases p with
  | mk x site => cases site <;> exact ⟨run.invokes.fresh,rfl⟩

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

end JsProof.Test262.SmClassArrow
