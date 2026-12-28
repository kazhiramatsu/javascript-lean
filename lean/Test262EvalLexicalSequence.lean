import Test262EvalLexicalInvoke

/-!
The four successful declarations allocate distinct slots. Two subsequent ordinary reads throw distinct ReferenceError instances even though typeof succeeds. The original outer lexical address and value remain accessible.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalLexical
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open GeneratorMeta (World fn link hidden)
open EvalResult (Site Engine)
open LexicalInit (Store Chain reserve initialized install access)
open EvalStrictness (reference inherited ctor)

/-- Read outside the eval context. Both observations have to succeed:
unresolvable under typeof and a real ReferenceError on ordinary access. -/
def missing (s : State) (_caller : Bool) (name : String) : Option (V × State) := do
  guard (AsyncNamedScope.get (select name s.active) = none)
  checkedError s

structure Missing (s : State) (caller : Bool) (name : String) (e : V) (t : State) : Prop where
  unresolved : AsyncNamedScope.get (select name s.active) = none
  query : observe s caller true name = some (.normal (str "undefined"),s)
  thrown : observe s caller false name = some (.thrown e,t)
  comparison : inherited e t.realm = some (.object ctor)

theorem missing_iff {s caller name e t} :
    missing s caller name = some (e,t) ↔ Missing s caller name e t := by
  constructor
  · intro ok
    obtain ⟨_,absent,ok⟩ := unpack ok
    have miss := ScopeEval.allowed absent
    obtain ⟨query,read⟩ := typeOf_missing caller miss
    obtain ⟨thrown,compare⟩ := checkedError_iff.mp ok
    exact ⟨miss,query,read.trans (congrArg some thrown),compare⟩
  · rintro ⟨absent,_,thrown,compare⟩
    rw [(typeOf_missing caller absent).2] at thrown
    exact repack (show _ = some () by simp [guard,absent])
      (checkedError_iff.mpr ⟨Option.some.inj thrown,compare⟩)

structure Sequence where
  outer : Declaration
  shadow : Request
  shadowDirective : Request
  standalone : Request
  standaloneDirective : Request
  deriving Lean.ToExpr

def Sequence.kind (p : Sequence) := p.outer.kind.family
def Sequence.first (p : Sequence) := initializedState {} p.outer

def run (caller : Bool) (p : Sequence) : Option State := do
  let a ← call p.first p.kind p.outer.name false p.shadow
  let b ← call a p.kind p.outer.name true p.shadowDirective
  let c ← call b p.kind "xNonStrict" false p.standalone
  let (e,d) ← missing c caller "xNonStrict"
  let f ← call d p.kind "xStrict" true p.standaloneDirective
  let (later,t) ← missing f caller "xStrict"
  guard (e ≠ later)
  guard (LexicalInit.lookup 0 t.memory =
    some ⟨p.outer.kind.fixed,.initialized (boundValue {} p.outer)⟩)
  pure t

structure Observed (caller : Bool) (p : Sequence) (t : State) : Prop where
  outer : establish {} p.outer = some p.first
  chain : ∃ a b c e d f later,
    Called caller p.first p.kind p.outer.name false p.shadow a ∧
    Called caller a p.kind p.outer.name true p.shadowDirective b ∧
    Called caller b p.kind "xNonStrict" false p.standalone c ∧
    Missing c caller "xNonStrict" e d ∧
    Called caller d p.kind "xStrict" true p.standaloneDirective f ∧
    Missing f caller "xStrict" later t ∧ e ≠ later
  retained : LexicalInit.lookup 0 t.memory =
    some ⟨p.outer.kind.fixed,.initialized (boundValue {} p.outer)⟩

theorem run_iff {caller p t} : run caller p = some t ↔ Observed caller p t := by
  constructor
  · intro ok
    obtain ⟨a,one,ok⟩ := unpack ok
    obtain ⟨b,two,ok⟩ := unpack ok
    obtain ⟨c,three,ok⟩ := unpack ok
    obtain ⟨⟨e,d⟩,missing,ok⟩ := unpack ok
    obtain ⟨f,four,ok⟩ := unpack ok
    obtain ⟨⟨later,u⟩,second,ok⟩ := unpack ok
    obtain ⟨_,distinct,ok⟩ := unpack ok
    obtain ⟨_,kept,ok⟩ := unpack ok
    cases ok
    exact ⟨establishes ..,⟨a,b,c,e,d,f,later,(call_iff caller).mp one,(call_iff caller).mp two,
      (call_iff caller).mp three,missing_iff.mp missing,(call_iff caller).mp four,
      missing_iff.mp second,ScopeEval.allowed distinct⟩,ScopeEval.allowed kept⟩
  · rintro ⟨_,⟨a,b,c,e,d,f,later,one,two,three,missing,four,second,distinct⟩,kept⟩
    exact repack ((call_iff caller).mpr one) (repack ((call_iff caller).mpr two)
      (repack ((call_iff caller).mpr three) (repack (missing_iff.mpr missing)
      (repack ((call_iff caller).mpr four) (repack (missing_iff.mpr second)
      (repack (show _ = some () by simp [guard,distinct])
        (repack (show _ = some () by simp [guard,kept]) rfl)))))))

theorem Missing.store {s caller name e t} (ok : Missing s caller name e t) :
    t.active = s.active ∧ t.next = s.next ∧ t.memory = s.memory := by
  have read := ok.thrown
  rw [(typeOf_missing caller ok.unresolved).2] at read
  cases read
  exact ⟨rfl,rfl,rfl⟩

theorem Observed.outer_binding {caller p t} (ok : Observed caller p t) :
    observe t caller false p.outer.name = some (.normal (boundValue {} p.outer),t) ∧
    t.next = 5 := by
  obtain ⟨a,b,c,e,d,f,later,one,two,three,first,four,last,_⟩ := ok.chain
  have same : t.active = p.first.active := by
    rw [last.store.1,four.restore.1,first.store.1,three.restore.1,two.restore.1,one.restore.1]
  have address : AsyncNamedScope.get (select p.outer.name t.active) = some 0 := by
    rw [same]
    change AsyncNamedScope.get (select p.outer.name
      (initializer p.outer (enter {} p.outer)).2.active) = _
    rw [(initializer_cells _ _).2.1,(shadows _ _).1]
    rfl
  refine ⟨repack (LexicalInit.ready address ok.retained caller) rfl,?_⟩
  rw [last.store.2.1,four.restore.2.1,first.store.2.1,three.restore.2.1,two.restore.2.1,
    one.restore.2.1]
  change (initializer p.outer (enter {} p.outer)).2.next + 1 + 1 + 1 + 1 = 5
  rw [(initializer_cells _ _).2.2]
  rfl

end JsProof.Test262.EvalLexical
