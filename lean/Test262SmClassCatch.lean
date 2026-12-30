import Test262SmClassCatchTry
import Test262SmClassLoopConstructor

/-!
The constructor applies the derived-return rule only after the protected block and its possible handler return. The final uninitialized receiver failure is outside both catches.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassCatch
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready next)
open TryCatch (World Action Handler)


open Classes.Derived (State intrinsic install functionPrototype objectPrototype ctor proto)

def setup : State :=
  let (base,h) := install intrinsic (some "base") functionPrototype (some objectPrototype)
  let (derived,t) := install h (some "derived") base.ctor (some base.proto)
  {env:=t,parent:=some base,child:=derived}

theorem derived :
    setup.self = none ∧ ∃ parent, setup.parent = some parent ∧
    setup.env.h.node setup.child.ctor = some (ctor parent.ctor setup.child.proto) ∧
    setup.env.h.node setup.child.proto = some (proto (some parent.proto) setup.child.ctor) :=
  ⟨rfl,⟨4,5,[]⟩,rfl,rfl,rfl⟩

def End.error : End → SmIntrinsicError.Kind
  | .bare => .reference
  | .null => .typeError

def answer (p : Program) :=
  Classes.Derived.finish setup.self (.returned p.exit.value)

theorem late (p : Program) :
    SmClassLoop.classify setup (answer p) = some (some p.exit.error) := by
  unfold answer
  cases p.exit <;> rfl

def approved (p : Program) := decide (p.exit.error = p.expected)

structure Runs (p : Program) : Prop where
  early : ∀ args, TryFlow.Execution .undef (protectedBody args p.entry)
    (some (rescue p.rescue)) none HarnessSelf.initial (.returned p.exit.value,p.afterTry)
  thrownLater : SmClassLoop.classify setup (answer p) = some (some p.expected)
  observed : Checked p.expected p.afterTry (next p.expected p.afterTry)

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,decide_eq_true_eq]
  constructor
  · intro ok
    exact ⟨body p,(late p).trans (congrArg (fun k => some (some k)) ok),(ready p).checked _⟩
  · intro ok
    exact Option.some.inj (Option.some.inj ((late p).symm.trans ok.thrownLater))

theorem Runs.distinct {p} (ok : Runs p) (first : p.entry = .missing) :
    let t := next p.expected p.afterTry
    t.node HarnessSelf.initial.nodes.length = some SmIntrinsicError.Kind.reference.object ∧
    t.node p.afterTry.nodes.length = some p.expected.object ∧
    p.afterTry.nodes.length ≠ HarnessSelf.initial.nodes.length := by
  have old := hidden_error first
  exact ⟨ok.observed.effects.2.2 _ _ old.1,ok.observed.added,old.2⟩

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

end JsProof.Test262.SmClassCatch
