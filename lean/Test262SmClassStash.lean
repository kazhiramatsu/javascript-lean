import Test262SmClassStashCalls

/-!
The complete escaped-constructor Script checks three distinct ReferenceErrors and then compares the initialized this binding with the object retained in the separate outer cell.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassStash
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
open SmClassArrow (Code Closure Live Invoked save call read denied early late)

def approved (p : Program) := eligible p && compare p

structure Runs (p : Program) : Prop where
  valid : eligible p = true
  failed : Failed p
  early : Invoked (superCall p none) (thisArrow p) (escaped p)
    (.thrown (.object (escaped p).errors.nodes.length)) (unbound p)
  caught : Checked .reference (escaped p).errors (unbound p).errors
  bound : Initialized p
  repeated : Preserved p
  same : Properties.same (.object (id p)) (.object (id p)) = true

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true_iff]
  constructor
  · rintro ⟨valid,_⟩
    have f := failed valid
    have early := f.probe (superCall p none)
    have first := initialized f
    exact ⟨valid,f,early.1,early.2.1,first,first.preserves,(Properties.same_iff _ _).mpr rfl⟩
  · intro ok
    exact ⟨ok.valid,ok.bound.compares⟩

theorem Runs.errors {p} (ok : Runs p) :
    (last p).errors.nodes.length = HarnessSelf.initial.nodes.length + 3 ∧
    (last p).errors.node (inside p).errors.nodes.length =
      some SmIntrinsicError.Kind.reference.object ∧
    (last p).errors.node (escaped p).errors.nodes.length =
      some SmIntrinsicError.Kind.reference.object ∧
    (last p).errors.node (filled p).errors.nodes.length =
      some SmIntrinsicError.Kind.reference.object := by
  have a := ok.failed.check
  have b := ok.caught
  have c := ok.repeated.checked
  have same : (filled p).errors = (unbound p).errors := rfl
  refine ⟨?_,c.effects.2.2 _ _ (b.effects.2.2 _ _ a.added),
    c.effects.2.2 _ _ b.added,c.added⟩
  rw [c.effects.1,same,b.effects.1,a.effects.1]
  rfl

theorem Runs.result {p} (ok : Runs p) :
    (last p).frame.self = some (id p) ∧
    ∃ obj, (last p).frame.env.h.node (id p) = some obj ∧
      obj.prototype = some objectPrototype ∧
      obj.own (key "prop") = some (.fresh (num p.prop)) ∧
      (Values.Number.ofNat p.prop).finiteUnits = some (false,p.prop*2^1074) :=
  ⟨ok.repeated.receiver,_,ok.repeated.old,rfl,property ok.valid⟩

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

end JsProof.Test262.SmClassStash
