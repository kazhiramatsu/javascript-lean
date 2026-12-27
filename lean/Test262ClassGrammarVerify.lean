import Test262ClassGrammarSyntax

/-!
The pinned helper probes non-enumerability and configurability. A writable
method also undergoes the shared write and restoration checks. The resulting
deleted property is observable in the final heap.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Grammar
open Values Objects

def probe (h : Store) (name : String) (key : Text) (writable : Bool) : Option Store := do
  let c ← lookup name h.extra.classes
  let o ← h.node c.proto
  let k := Key.string key
  let property ← o.own k
  match property with
  | .data old true false true =>
    if writable then
      let trial ← WithProperties.trial old
      return WithProperties.trip h c.proto o k old trial false
    else none
  | .accessor _ _ false true =>
    if writable then none else some (h.setNode c.proto (o.erase k))
  | _ => none

theorem accessor_hidden {h : Store} {i key o g s}
    (node : h.node i = some o)
    (found : o.own (.string key) = some (.accessor g s false true)) :
    ¬ Properties.Enumerates h i (.string key) := by
  intro path
  cases path with
  | own current hit visible =>
    cases Option.some.inj (node.symm.trans current)
    rw [found] at hit; cases hit; cases visible
  | parent current absent _ _ =>
    cases Option.some.inj (node.symm.trans current)
    rw [found] at absent; cases absent

inductive Probe (h : Store) (i : ObjectId) (key : Text) : Bool → Store → Prop where
  | method : WithProperties.trial old = some trial →
      (∀ call, WithProperties.Probe call h i (.string key) old trial false after) →
      Probe h i key true after
  | accessor : h.node i = some o →
      o.own (.string key) = some (.accessor g s false true) →
      (¬ Properties.Enumerates h i (.string key)) →
      Properties.delete h i (.string key) = some (.normal true,after) →
      after.node i = some final → final.own (.string key) = none → Probe h i key false after

def Verified (h : Store) (name : String) (key : Text) (writable : Bool) (after : Store) : Prop :=
  ∃ c, lookup name h.extra.classes = some c ∧ Probe h c.proto key writable after

theorem verified {h x k w after} (ok : probe h x k w = some after) :
    Verified h x k w after := by
  rw [probe] at ok
  obtain ⟨c,cls,ok⟩ := splitBind ok
  obtain ⟨o,node,ok⟩ := splitBind ok
  obtain ⟨property,found,ok⟩ := splitBind ok
  refine ⟨c,cls,?_⟩
  split at ok
  · cases w with
    | false => cases ok
    | true =>
      obtain ⟨trial,chosen,ok⟩ := splitBind ok
      cases ok
      exact .method chosen (fun call => WithProperties.trip_probe call node found trial)
  · cases w with
    | true => cases ok
    | false =>
      cases ok
      obtain ⟨del,post,gone⟩ := Properties.delete_present node found rfl
      exact .accessor node found (accessor_hidden node found) del post gone
  · cases ok

theorem Probe.deleted {h i key flag after} (ok : Probe h i key flag after) :
    ∃ o, after.node i = some o ∧ o.own (.string key) = none := by
  cases ok with
  | method _ valid =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,node,absent⟩ :=
      valid (fun _ _ _ heap => (.typeError,heap))
    exact ⟨_,node,absent⟩
  | accessor _ _ _ _ node absent => exact ⟨_,node,absent⟩
end JsProof.Test262.Classes.Grammar
