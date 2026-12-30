import Test262SmSuperDispatchOps

/-!
The active class determines which constructor is reached. Every successful call forwards the selected newTarget and arguments to that constructor, with or without an explicit super expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperDispatch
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

theorem lookup_success {p s f t} (hit : lookup p s = (.ok f,t)) :
    t = s ∧ ∃ o b, s.heap.node p.active = some o ∧ o.prototype = some f ∧ p.classify f = some b := by
  unfold lookup at hit
  cases node : s.heap.node p.active with
  | none => rw [node] at hit;cases hit
  | some o =>
    rw [node] at hit
    cases o with
    | mk proto ext props =>
      cases proto with
      | none => cases hit
      | some i =>
        dsimp only at hit
        cases cap : p.classify i with
        | none => rw [cap] at hit;cases hit
        | some b =>
          rw [cap] at hit
          cases hit
          exact ⟨rfl,_,_,rfl,rfl,cap⟩

theorem lookup_at {p s obj f b}
    (node : s.heap.node p.active = some obj) (link : obj.prototype = some f)
    (cap : p.classify f = some b) : lookup p s = (.ok f,s) := by
  cases obj with
  | mk proto ext props =>
    change proto = _ at link
    cases link
    simp only [lookup,node,cap]
    rfl

def Resolves (p : Plan) (s : State) (f : Nat) (b : Bool) :=
  ∃ o, s.heap.node p.active = some o ∧ o.prototype = some f ∧ p.classify f = some b

theorem resolved {p s f t b} (hit : lookup p s = (.ok f,t)) (cap : (p.classify f).getD false = b) :
    t = s ∧ Resolves p s f b := by
  obtain ⟨same,obj,c,node,link,kind⟩ := lookup_success hit
  rw [kind] at cap
  cases cap
  exact ⟨same,_,node,link,kind⟩

theorem nonconstructor {p form args n s t}
    (ran : Invoked p form args n s (.stopped .invalid .invalid,t)) :
    t = s ∧ ∃ f, Resolves p s f false := by
  cases form with
  | implicit =>
    cases ran with
    | nonCtor found cap =>
      obtain ⟨rfl,ok⟩ := resolved found cap
      exact ⟨rfl,_,ok⟩
  | explicit =>
    cases ran with
    | invalid found arg cap =>
      dsimp only [ops,supplied] at arg
      cases arg
      obtain ⟨rfl,ok⟩ := resolved found cap
      exact ⟨rfl,_,ok⟩

def binding : Form → Nat → Option Nat
  | .implicit,_ => none
  | .explicit,i => some i

theorem build_success {p s f args n i t} (hit : build p s f args n = (.ok i,t)) :
    p.construct s.heap f args n = some (i,t.heap) ∧ t.bound = s.bound := by
  unfold build at hit
  cases ran : p.construct s.heap f args n with
  | none => rw [ran] at hit;cases hit
  | some u =>
    rw [ran] at hit
    cases u
    cases hit
    exact ⟨rfl,rfl⟩

theorem receives {p form args n h i t}
    (ran : Invoked p form args n ⟨h,none⟩ (.normal i,t)) :
    ∃ f, Resolves p ⟨h,none⟩ f true ∧
      p.construct h f args n = some (i,t.heap) ∧ t.bound = binding form i := by
  cases form with
  | implicit =>
    cases ran with
    | returned found cap done =>
      obtain ⟨rfl,ok⟩ := resolved found cap
      exact ⟨_,ok,build_success done⟩
  | explicit =>
    cases ran with
    | normal found arg cap called bound after =>
      dsimp only [ops,supplied] at found arg cap called bound after
      cases arg
      obtain ⟨rfl,ok⟩ := resolved found cap
      obtain ⟨built,unset⟩ := build_success called
      rw [bindThis,unset] at bound
      cases bound
      cases after
      exact ⟨_,ok,built,rfl⟩

theorem forwards {p args n h f i t} (found : Resolves p ⟨h,none⟩ f true)
    (ran : p.construct h f args n = some (i,t)) (form : Form) :
    Invoked p form args n ⟨h,none⟩ (.normal i,⟨t,binding form i⟩) := by
  obtain ⟨o,node,link,cap⟩ := found
  have read := lookup_at node link cap
  have ctor : (p.classify f).getD false = true := by rw [cap];rfl
  have call : build p ⟨h,none⟩ f args n = (.ok i,⟨t,none⟩) := by
    simp only [build,ran]
  cases form with
  | implicit => exact .returned read ctor call
  | explicit => exact .normal read rfl ctor call rfl rfl

end JsProof.Test262.SmSuperDispatch
