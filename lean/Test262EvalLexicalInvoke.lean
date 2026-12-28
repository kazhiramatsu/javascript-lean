import Test262EvalLexicalInner

/-!
Individual invocation checks separate read-before-initialization and normal declarations. The projection is equivalent to actual PerformEval and the inherited constructor observation. No admitted early error or unsupported access is substituted for a temporal fault.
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

inductive Family where
  | constant | mutable | classDecl
  deriving Lean.ToExpr,DecidableEq

def Kind.family : Kind → Family
  | .constant => .constant
  | .mutable _ => .mutable
  | .classDecl => .classDecl

structure Request where
  direct : Bool
  text : Text
  deriving Lean.ToExpr

def Request.site (p : Request) (caller : Bool) := Site.mk caller p.direct

def checkedError (s : State) : Option (V × State) := do
  let (.thrown e,t) := fail s | none
  let expected ← inherited e t.realm
  guard (Properties.same expected (.object ctor))
  pure (e,t)

theorem checkedError_iff {s e t} :
    checkedError s = some (e,t) ↔
      fail s = (.thrown e,t) ∧ inherited e t.realm = some (.object ctor) := by
  constructor
  · intro ok
    obtain ⟨v,get,ok⟩ := unpack ok
    obtain ⟨_,eq,ok⟩ := unpack ok
    cases ok
    have hit : v = .object ctor := (Properties.same_iff _ _).mp (ScopeEval.allowed eq)
    rw [hit] at get
    exact ⟨rfl,get⟩
  · rintro ⟨threw,get⟩
    unfold fail at threw
    cases threw
    exact repack get (repack (show _ = some () from rfl) rfl)

def noInit (_caller : Bool) (q : Request) : Option (V × State) := do
  let some ⟨_,true,d⟩ := inner q.text | none
  let (e,t) ← checkedError (enter {} d)
  pure (e,leave {} t)

structure Premature (caller : Bool) (q : Request) (e : V) (t : State) : Prop where
  earlyRead : ∃ flag d,
    inner q.text = some ⟨flag,true,d⟩ ∧ Recovered q.text ⟨flag,true,d⟩ ∧
    invoke {} (q.site caller) q.text = some (.thrown e,t) ∧
    t.memory = reserve 0 d.kind.fixed [] ∧ t.active = []
  caught : inherited e t.realm = some (.object ctor)

theorem noInit_iff {caller q e t} : noInit caller q = some (e,t) ↔ Premature caller q e t := by
  constructor
  · intro ok
    cases input : inner q.text with
    | none => rw [noInit,input] at ok; cases ok
    | some p =>
      obtain ⟨flag,b,d⟩ := p
      rw [noInit,input] at ok
      cases b with
      | false => cases ok
      | true =>
        obtain ⟨⟨err,u⟩,caught,ok⟩ := unpack ok
        obtain ⟨threw,read⟩ := checkedError_iff.mp caught
        cases ok
        have hit := premature input {} (q.site caller)
        rw [threw] at hit
        unfold fail at threw
        cases threw
        exact ⟨⟨flag,d,input,AnnexConflict.text_sound input,hit,rfl,rfl⟩,read⟩
  · rintro ⟨⟨flag,d,input,_,hit,_,_⟩,read⟩
    rw [premature input] at hit
    cases hit
    rw [noInit,input]
    exact repack (checkedError_iff.mpr ⟨rfl,read⟩) rfl

def call (s : State) (family : Family) (name : String) (directive : Bool) (q : Request) :
    Option State := do
  let p ← inner q.text
  guard (p.directive = directive)
  guard (!p.early)
  guard (p.decl.name = name)
  guard (p.decl.kind.family = family)
  pure (leave s (initializedState s p.decl))

structure Called (caller : Bool) (s : State) (family : Family) (name : String)
    (flag : Bool) (q : Request) (t : State) : Prop where
  declaration : ∃ k : Kind, k.family = family ∧ inner q.text = some ⟨flag,false,⟨name,k⟩⟩ ∧
    Recovered q.text ⟨flag,false,⟨name,k⟩⟩ ∧ t = leave s (initializedState s ⟨name,k⟩)
  invocation : invoke s (q.site caller) q.text = some (EvalResult.transfer (raw flag),t)

theorem call_iff (caller : Bool) {s family name directive q t} :
    call s family name directive q = some t ↔ Called caller s family name directive q t := by
  constructor
  · intro ok
    obtain ⟨⟨flag,early,⟨x,k⟩⟩,input,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    obtain ⟨_,last,ok⟩ := unpack ok
    obtain ⟨_,binding,ok⟩ := unpack ok
    obtain ⟨_,shape,ok⟩ := unpack ok
    have direct : flag = directive := ScopeEval.allowed same
    have id : x = name := ScopeEval.allowed binding
    have notEarly : (!early) = true := ScopeEval.allowed last
    cases ok
    cases direct
    cases id
    cases early with
    | true => cases notEarly
    | false =>
      exact ⟨⟨k,ScopeEval.allowed shape,input,AnnexConflict.text_sound input,rfl⟩,
        invokes input _ _⟩
  · rintro ⟨⟨k,rfl,input,_,rfl⟩,_⟩
    have ok1 : guard (directive = directive) = some () := by simp [guard]
    have ok2 : guard (name = name) = some () := by simp [guard]
    have ok3 : guard (k.family = k.family) = some () := by simp [guard]
    exact repack input (repack ok1 (repack (show _ = some () from rfl) (repack ok2 (repack ok3 rfl))))

theorem Called.restore {caller s family name flag q t}
    (ok : Called caller s family name flag q t) :
    t.active = s.active ∧ t.next = s.next + 1 ∧
      ∀ i, i < s.next → LexicalInit.lookup i t.memory = LexicalInit.lookup i s.memory := by
  obtain ⟨⟨k,_,_,_,rfl⟩,_⟩ := ok
  exact EvalLexical.restore _ _

end JsProof.Test262.EvalLexical
