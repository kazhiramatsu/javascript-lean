import Test262SmClassArrowRead

/-!
The pre-super callback is present only in local forms. The escaping form stores its callback for the caller. A second saved arrow optionally supplies the SuperCall.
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

def initial (p : Program) := create intrinsic p.site.name HarnessSelf.initial

def reader (p : Program) := save (initial p) p.reader .read

def earlyState (p : Program) : Activation :=
  match p.site with
  | .shared y => (save (reader p).2 y .construct).2
  | _ => (reader p).2

def constructor (p : Program) : Option Closure :=
  match p.site with
  | .shared y => some (save (reader p).2 y .construct).1
  | _ => none

def active (p : Program) : Activation :=
  match p.site with
  | .escape _ => earlyState p
  | _ => denied (earlyState p)

def complete (p : Program) := bound (active p)
def result (p : Program) := (active p).frame.env.h.nodes.length

structure Saved (p : Program) : Prop where
  linked : Live (reader p).1 (earlyState p)
  readerCode : (reader p).1.code = .read
  empty : (earlyState p).frame.self = none
  ready : Ready (earlyState p).errors
  both : ∀ c, constructor p = some c → Live c (earlyState p) ∧
    c.code = .construct ∧ c.id ≠ (reader p).1.id ∧ c.home = (reader p).1.home

theorem prepared {p} (sep : Distinct p) : Saved p := by
  have live := (saved (initial p) p.reader .read).1
  cases p with
  | mk x site =>
    cases site with
    | shared y =>
      change x ≠ y at sep
      refine ⟨live.alongside sep .construct,rfl,rfl,SmIntrinsicError.initial,?_⟩
      intro c h
      cases h
      exact ⟨(saved _ _ _).1,rfl,Ne.symm (live.distinct y .construct),rfl⟩
    | _ => exact ⟨live,rfl,rfl,SmIntrinsicError.initial,fun _ h => nomatch h⟩

def Probed (p : Program) :=
  match p.site with
  | .escape _ => active p = earlyState p
  | _ => Invoked bindNow (reader p).1 (earlyState p)
      (.thrown (.object (earlyState p).errors.nodes.length)) (active p) ∧
    Checked .reference (earlyState p).errors (active p).errors

theorem Saved.before {p} (ok : Saved p) : Probed p := by
  have e := early ok.linked ok.readerCode ok.empty ok.ready bindNow
  cases p with
  | mk x site =>
    cases site with
    | escape => rfl
    | _ => exact ⟨e.1,e.2.1⟩

theorem Saved.stored {p} (ok : Saved p) :
    Live (reader p).1 (active p) ∧ (active p).frame.self = none ∧
    ∀ c, constructor p = some c → Live c (active p) := by
  have first := ok.linked
  cases p with
  | mk x site =>
    cases site <;> refine ⟨⟨first.frame,first.slot,first.allocated⟩,ok.empty,?_⟩ <;>
      intro c h <;> have second := (ok.both _ h).1 <;>
      exact ⟨second.frame,second.slot,second.allocated⟩

def Invoke (p : Program) : SmClassEval.ResultOf :=
  match constructor p with
  | none => bindNow (active p)
  | some c => call bindNow c (active p)

structure Constructed (p : Program) : Prop where
  dispatch : ∀ c, constructor p = some c →
    Invoked bindNow c (active p) (.normal (.object (result p))) (complete p)
  returned : Invoke p = (.normal (.object (result p)),complete p)
  base : Classes.Derived.superCall SmClassEval.derived (active p).frame =
    some (.normal,(complete p).frame)
  boundThis : (complete p).frame.self = some (result p)
  before : (active p).frame.env.h.node (result p) = none
  fresh : (complete p).frame.env.h.node (result p) = some (instanceObj (active p))
  retained : Live (reader p).1 (complete p)

theorem Saved.constructed {p} (ok : Saved p) : Constructed p := by
  have old := ok.stored
  have bind := SmClassEval.initialize_once old.2.1
  have base := SmClassEval.constructed (active p)
  have invoked : ∀ c, constructor p = some c →
      Invoked bindNow c (active p) (.normal (.object (result p))) (complete p) :=
    fun c h => lexical_super (old.2.2 c h) (ok.both c h).2.1 old.2.1
  refine ⟨invoked,?_,bind.1,bind.2.1,base.2.1,base.2.2.1,old.1.bound⟩
  unfold Invoke
  cases hit : constructor p with
  | none => exact bind.2.2
  | some c => exact (invoked c hit).called

end JsProof.Test262.SmClassArrow
