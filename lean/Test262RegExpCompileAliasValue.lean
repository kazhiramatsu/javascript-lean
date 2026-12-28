import Test262RegExpCompileAliasBinding

/-! Fresh literals, declared references, and normal compile calls can
all supply an assignment value. A compile returns the exact receiver.
A second declared reference is read after the method lookup. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileAlias
open Objects
open Values (Text)
open RegExpRecompile (Machine runtime method optional Pattern call called)
open Objects.RegExpRecompile (Compiled)
open RegExpSetSite (Literal)

inductive Input where
  | variableRef (name : String)
  | direct (p : Pattern)
  deriving Lean.ToExpr

def parameter (m : Machine) (name : String) (i : ObjectId) :
    Input → Option (Objects.Value × Machine)
  | .variableRef k => do return (.object (← reference m k),m)
  | .direct p => RegExpRecompile.argument m name i p

inductive Parameter (m : Machine) (name : String) (i : ObjectId) :
    Input → Objects.Value → Machine → Prop where
  | variableRef : Read m k j → Parameter m name i (.variableRef k) (.object j) m
  | direct : RegExpRecompile.Argument m name i p v t → Parameter m name i (.direct p) v t

theorem resolved (ok : parameter m name i a = some (v,t)) : Parameter m name i a v t := by
  cases a with
  | variableRef =>
    obtain ⟨_,ref,done⟩ := Assign.bind_some_iff.mp ok
    cases done;exact .variableRef (read ref)
  | direct => exact .direct (RegExpRecompile.evaluated ok)

def invoke (m : Machine) (name : String) (a : Input) (f : Option Text) :
    Option (ObjectId × Machine) := do
  let i ← reference m name
  if (method i).check m.heap then
    let (v,u) ← parameter m name i a
    let t ← call u i v (optional f) .normal
    return (i,t)
  else none

structure Invoked (m : Machine) (name : String) (a : Input) (f : Option Text)
    (i : ObjectId) (t : Machine) : Prop where
  bound : Read m name i
  lookup : (method i).Read m.heap
  result : ∃ p u, Parameter m name i a p u ∧
    Compiled runtime u (.object i) p (optional f) (.returned i,t)

theorem invoked (ok : invoke m name a f = some (i,t)) : Invoked m name a f i t := by
  obtain ⟨j,hit,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next path =>
    obtain ⟨⟨v,u⟩,arg,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,ran,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨read hit,RegExpMatch.Lookup.read path,v,u,resolved arg,called ran⟩
  next => cases rest

theorem copy_slots {m t : Machine} (old : m.slots j = some p)
    (run : Compiled runtime m (.object i) (.object j) f (.returned i,t)) :
    f = .undef ∧ (∃ q, t.slots i = some q ∧ q.source = p.source ∧ q.flags = p.flags) ∧
      ∀ k, k ≠ i → t.slots k = m.slots k := by
  cases run with
  | branded receiver params =>
    have hit : m.read (.object j) = some p := old
    rw [Objects.RegExpRecompile.require] at receiver
    split at receiver
    next =>
      cases receiver
      cases params with
      | clone slot eq finished =>
        cases Option.some.inj (hit.symm.trans slot)
        cases finished with
        | valid _ wrote =>
          exact ⟨eq,⟨_,wrote.committed.1,rfl,rfl⟩,wrote.committed.2⟩
      | convert miss _ => rw [hit] at miss;cases miss
    next => cases receiver

inductive Expression where
  | literal (x : Literal)
  | ref (k : String)
  | call (k : String) (a : Input) (flags : Option Text)
  deriving Lean.ToExpr

def evaluate (m : Machine) : Expression → Option (ObjectId × Machine)
  | .literal x => RegExpRecompile.allocate m false x
  | .ref k => do return (← reference m k,m)
  | .call k a f => invoke m k a f

inductive Evaluated (m : Machine) : Expression → ObjectId → Machine → Prop where
  | literal : RegExpRecompile.Allocated m false x i t → Evaluated m (.literal x) i t
  | ref : Read m k i → Evaluated m (.ref k) i m
  | call : Invoked m k a f i t → Evaluated m (.call k a f) i t

theorem evaluated (ok : evaluate m x = some (i,t)) : Evaluated m x i t := by
  cases x with
  | literal => exact .literal (RegExpRecompile.allocated ok)
  | ref =>
    obtain ⟨_,ref,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .ref (read ref)
  | call => exact .call (invoked ok)

end JsProof.Test262.RegExpCompileAlias
