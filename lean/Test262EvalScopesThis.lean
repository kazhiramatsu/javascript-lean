import Test262EvalScopesNested

/-!
An ordinary unbound call binds this before evaluating its body. A later strict eval directive never rebinds this. Indirect invocation always reads globalThis. Verify the resulting global descriptor or absence of the temporary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalScopes
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken)
open FunctionNew.Read (Reader)
open FunctionAccess (Mode)
open Objects.Compound
open EvalResult (Site Engine)
open GeneratorMeta (hidden flag)

structure Call where
  direct : Bool
  text : Text
  deriving Lean.ToExpr

def Call.route (c : Call) : Route := if c.direct then .direct else .comma

def Call.typed (c : Call) (strict : Bool) (q : Query) : Prop :=
  decode c.text = some (.body strict q)

def checkKind (c : Call) (q : Query) : Bool :=
  match decode c.text with
  | some (.body _ inner) => decide (q = inner)
  | _ => false

theorem kind_iff {c q} :
    checkKind c q = true ↔ ∃ d, c.typed d q := by
  cases h : decode c.text with
  | none =>
    rw [checkKind,h]
    constructor
    · exact nofun
    · rintro ⟨_,bad⟩
      unfold Call.typed at bad
      rw [h] at bad
      cases bad
  | some source =>
    obtain ⟨d,u,e,_⟩ := decoded h
    cases e
    rw [checkKind,h]
    constructor
    · intro ok
      have eq : q = u := of_decide_eq_true ok
      cases eq
      exact ⟨d,h⟩
    · rintro ⟨flag,read⟩
      unfold Call.typed at read
      rw [h] at read
      cases read
      exact decide_eq_true rfl

structure ThisCase where
  call : Call
  routine : Bool
  initialNull : Bool
  undefined : Bool
  deriving Lean.ToExpr

def ThisCase.expected (p : ThisCase) := if p.undefined then Objects.Value.undef else globalThis

def ThisCase.initial (p : ThisCase) : State :=
  if p.routine then
    EvalScopes.initial [variableSlot "thisValue" (if p.initialNull then .primitive .null else .undef)] []
  else EvalScopes.initial [] []

def ThisCase.entry (caller : Bool) (p : ThisCase) :=
  if p.routine then p.initial.call 1 caller else p.initial

def ThisCase.restore (p : ThisCase) (u : State) (v : V) :=
  let g := closeEval p.initial u
  if p.routine then g.update "thisValue" v else some g

def ThisCase.slot (p : ThisCase) :=
  if p.routine then some (Descriptor.data p.expected true true false) else none

def thisRun (caller : Bool) (p : ThisCase) : Option State := do
  guard (checkKind p.call .receiver)
  let (v,s) ← invoke (p.entry caller) caller p.call.route p.call.text
  let t ← p.restore s v
  guard (Properties.same v p.expected)
  guard (t.slot "thisValue" = p.slot)
  pure t

structure ThisChecked (caller : Bool) (p : ThisCase) (t : State) : Prop where
  text : ∃ d, p.call.typed d .receiver
  called : ∃ s, Applied (p.entry caller) caller p.call.route p.call.text p.expected s ∧
    p.restore s p.expected = some t
  recorded : t.slot "thisValue" = p.slot

theorem this_iff {caller p t} : thisRun caller p = some t ↔ ThisChecked caller p t := by
  constructor
  · intro ok
    obtain ⟨_,kind,ok⟩ := unpack ok
    obtain ⟨⟨v,s⟩,call,ok⟩ := unpack ok
    obtain ⟨u,store,ok⟩ := unpack ok
    obtain ⟨_,equal,ok⟩ := unpack ok
    obtain ⟨_,slot,ok⟩ := unpack ok
    cases ok
    have eq := (Properties.same_iff _ _).mp (ScopeEval.allowed equal)
    subst v
    exact ⟨kind_iff.mp (ScopeEval.allowed kind),⟨s,invoke_iff.mp call,store⟩,ScopeEval.allowed slot⟩
  · rintro ⟨text,⟨s,call,store⟩,slot⟩
    have kind := kind_iff.mpr text
    have eq := (Properties.same_iff p.expected p.expected).mpr rfl
    exact repack (show _ = some () by simp [guard,kind]) (repack (invoke_iff.mpr call)
      (repack store (repack (show _ = some () by simp [guard,eq])
        (repack (show _ = some () by simp [guard,slot]) rfl))))

theorem ThisChecked.value {caller p t} (ok : ThisChecked caller p t) :
    p.expected = if p.call.direct && p.routine then implicitThis caller else globalThis := by
  obtain ⟨⟨d,text⟩,⟨s,⟨d',q,u,w,⟨r,h,_,eq⟩,read,_,call,_⟩,_⟩,_⟩ := ok
  unfold Call.typed at text
  rw [text] at read
  cases read
  cases eq
  change some (_,_) = _ at call
  have receiverEq := (Prod.mk.inj (Option.some.inj call)).1.symm
  obtain ⟨⟨route,arg⟩,routine,initialNull,expected⟩ := p
  cases route <;> cases routine <;> exact receiverEq

end JsProof.Test262.EvalScopes
