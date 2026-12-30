import Test262SmSuperProxyConstruct

/-!
Exactly one missing-method error and two invariant violations. The real Reflect.construct call on the ordinary target succeeds, so no success certificate can silently fix the spelling.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperProxy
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
open SmSuperDispatch (Form)
open Objects.Proxies
open FunctionNew (ordinary)

def e0 := HarnessSelf.initial
def e1 := SmIntrinsicError.next .typeError e0
def e2 := SmIntrinsicError.next .typeError e1
def e3 := SmIntrinsicError.next .typeError e2

def approved (p : Program) := fresh p &&
  match p.method with
  | .transcribed => true
  | .construct => false

structure Runs (p : Program) : Prop where
  names : fresh p = true
  changed : Objects.Set deny (start p) 8 (key "prototype") (num p.ordinaryValue) (.object 8) 1
    (.normal true,assigned p)
  missing : invoke p p.method = some (.typeError,withArgs p)
  first : Checked .typeError e0 e1
  before : TargetSuper.extendsFrom (withArgs p) 12 11
  proxy : Live (explicit p) 17 15 16 14
  failure : attempt p.report .explicit (explicit p) 17 = some (.typeError,explicit p)
  second : Checked .typeError e1 e2
  preserved : TargetSuper.extendsFrom (explicit p) 12 11
  proxyAgain : Live (implicit p) 21 19 20 18
  failedAgain : attempt p.report .implicit (implicit p) 21 = some (.typeError,implicit p)
  third : Checked .typeError e2 e3

theorem base (p : Program) :
    TargetSuper.extendsFrom (withArgs p) 12 11 ∧ TargetSuper.extendsFrom (explicit p) 12 11 := by
  have ctor : (withArgs p).node 12 = some (TargetSuper.constructor p.parent 0 1 11) := rfl
  have keep := (wrap_shape (withArgs p) p.explicit).2.2.2.2 _ _ ctor
  have prove : ∀ h : Store, h.node 12 = some (TargetSuper.constructor p.parent 0 1 11) →
      0 < h.nodes.length → TargetSuper.extendsFrom h 12 11 := by
    intro h hit enough
    have one : Get deny h 12 (key "prototype") (.object 12) 1 (.normal (.object 11),h) :=
      ⟨_,.own hit rfl,.data⟩
    exact TargetSuper.heritage (get_iff.mp (one.mono enough))
  exact ⟨prove _ ctor (Nat.zero_lt_succ _),prove _ keep (Nat.zero_lt_succ _)⟩

theorem wrong_name {p} (fail : invoke p p.method = some (.typeError,withArgs p)) :
    p.method = .transcribed := by
  cases hit : p.method with
  | transcribed => rfl
  | construct =>
    rw [hit,(actual_constructor p).2.1] at fail
    cases fail

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true_iff]
  constructor
  · rintro ⟨names,allowed⟩
    have first := SmIntrinsicError.initial
    have second := first.after .typeError
    have third := second.after .typeError
    refine ⟨names,write p,?_,first.checked _,(base p).1,first_live p,(first_live p).failure _ _,
      second.checked _,(base p).2,second_live p,(second_live p).failure _ _,third.checked _⟩
    cases hit : p.method with
    | transcribed => exact miss_call _
    | construct => rw [hit] at allowed;cases allowed
  · intro ok
    refine ⟨ok.names,?_⟩
    rw [wrong_name ok.missing]

theorem Runs.distinct {p} (ok : Runs p) :
    e3.nodes.length = e0.nodes.length+3 ∧
    e3.node e0.nodes.length = some SmIntrinsicError.Kind.typeError.object ∧
    e3.node e1.nodes.length = some SmIntrinsicError.Kind.typeError.object ∧
    e3.node e2.nodes.length = some SmIntrinsicError.Kind.typeError.object := by
  refine ⟨?_,ok.third.effects.2.2 _ _ (ok.second.effects.2.2 _ _ ok.first.added),
    ok.third.effects.2.2 _ _ ok.second.added,ok.third.added⟩
  rw [ok.third.effects.1,ok.second.effects.1,ok.first.effects.1]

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

end JsProof.Test262.SmSuperProxy
