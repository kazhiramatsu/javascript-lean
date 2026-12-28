import Test262RegExpNameMatchCall
import ObjectGlobalBindingRules

/-! Two fresh Script vars on the global object and one independent
mutable lexical binding. Its cell exists during var initialization
and is initialized to null only after both string assignments. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNameMatch
open Objects
open Values (Text)
open Objects.TopLevel (Env Versions)
open PrimitiveHome (key)
open RegExpTemplate (text)
open StringScripts (World)
open RegExpIterator (globalId)

structure Binding where
  name : String
  value : Text
  deriving Lean.ToExpr

structure Header where
  first : Binding
  second : Binding
  result : String
  deriving Lean.ToExpr

structure Store where
  world : World
  locals : Versions
  deriving Lean.ToExpr

def beginScript (d : Header) : Option Store := do
  let base ← initial.node globalId
  let a ← (Env.mk base []).declare (.script false) (key d.result) .mutable
  let b ← a.declare (.script false) (key d.first.name) .variable
  let c ← b.declare (.script false) (key d.second.name) .variable
  let l ← c.assign (.script false) (key d.first.name) (text d.first.value)
  let r ← l.assign (.script false) (key d.second.name) (text d.second.value)
  let result ← r.initialize (key d.result) (.primitive .null)
  return ⟨initial.setNode globalId result.target,result.locals⟩

def Initialized (strict : Bool) (d : Header) (w : Store) :=
  ∃ base a b c l r scope,
    initial.node globalId = some base ∧
    (Env.mk base []).declare (.script strict) (key d.result) .mutable = some a ∧
    a.declare (.script strict) (key d.first.name) .variable = some b ∧
    b.declare (.script strict) (key d.second.name) .variable = some c ∧
    c.assign (.script strict) (key d.first.name) (text d.first.value) = some l ∧
    l.assign (.script strict) (key d.second.name) (text d.second.value) = some r ∧
    r.initialize (key d.result) (.primitive .null) = some scope ∧
    w = ⟨initial.setNode globalId scope.target,scope.locals⟩

theorem assign_mode (env : Env) (k : Key) (x : Objects.Value) (strict : Bool) :
    env.assign (.script strict) k x = env.assign (.script false) k x := by
  unfold Env.assign
  cases TopLevel.find k env.locals with
  | none =>
    cases env.target.own k with
    | none => rfl
    | some desc =>
      cases desc with
      | accessor => rfl
      | data _ a b c => cases a <;> cases b <;> cases c <;> rfl
  | some cell =>
    obtain ⟨v,b⟩ := cell
    cases v <;> cases b <;> rfl

theorem initialized (ok : beginScript d = some w) (strict : Bool) : Initialized strict d w := by
  unfold beginScript at ok
  obtain ⟨base,root,step1⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨a,lexical,step2⟩ := Assign.bind_some_iff.mp step1
  obtain ⟨b,first,step3⟩ := Assign.bind_some_iff.mp step2
  obtain ⟨c,second,step4⟩ := Assign.bind_some_iff.mp step3
  obtain ⟨l,left,step5⟩ := Assign.bind_some_iff.mp step4
  obtain ⟨r,right,step6⟩ := Assign.bind_some_iff.mp step5
  obtain ⟨scope,assigned,last⟩ := Assign.bind_some_iff.mp step6
  cases last
  exact ⟨base,a,b,c,l,r,scope,root,lexical,first,second,
    (assign_mode _ _ _ strict).trans left,(assign_mode _ _ _ strict).trans right,assigned,rfl⟩

def Store.env (w : Store) : Env :=
  ⟨(w.world.node globalId).getD {},w.locals⟩

theorem read_mode (env : Env) (k : Key) (strict : Bool) :
    env.read (.script strict) k = env.read (.script false) k := by
  unfold Env.read
  cases TopLevel.find k env.locals with
  | none =>
    cases env.target.own k with
    | none => rfl
    | some desc =>
      cases desc with
      | accessor => rfl
      | data _ a b c => cases a <;> cases b <;> cases c <;> rfl
  | some => rfl

def Store.set (w : Store) (target : String) (i : ObjectId) : Option Store := do
  let slot := key target
  let some ⟨some _,true⟩ := TopLevel.find slot w.locals | none
  let scope ← w.env.assign (.script false) slot (.object i)
  return ⟨w.world,scope.locals⟩

theorem Store.assigned (ok : Store.set w target i = some v) (strict : Bool) :
    v.world = w.world ∧ w.env.assign (.script strict) (key target) (.object i) = some v.env ∧
      v.env.read (.script strict) (key target) = some (.object i) := by
  unfold Store.set at ok
  dsimp only at ok
  cases hit : TopLevel.find (key target) w.locals with
  | none => rw [hit] at ok;cases ok
  | some c =>
    obtain ⟨value,flag⟩ := c
    cases value with
    | none => rw [hit] at ok;cases ok
    | some old =>
      cases flag with
      | false => rw [hit] at ok;cases ok
      | true =>
        have write : w.env.assign (.script false) (key target) (.object i) =
            some (w.env.push (key target) ⟨some (.object i),true⟩) := by
          unfold Env.assign
          change TopLevel.find (key target) w.env.locals = _ at hit
          rw [hit]
        rw [hit] at ok
        dsimp only at ok
        rw [write] at ok
        cases ok
        exact ⟨rfl,(assign_mode _ _ _ strict).trans write,
          TopLevel.read_head w.env (.script strict) _ _⟩

end JsProof.Test262.RegExpNameMatch
