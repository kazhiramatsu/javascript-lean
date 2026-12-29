import Test262DateJSONCall
import Test262DateUnboundRun

/-!
Snapshots resolve the borrowed built-in and its inherited call.
The exception assertion checks the actual inherited constructor.
A TypeError completion first acquires its own exception object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateJSONCall
open Objects Objects.Dates
open GeneratorMeta (V key)
open DateUnbound (has)

def visible (h : H) : Heap Unit := ⟨h.nodes,()⟩

theorem own {h i k v} (ok : has (visible h) i k v = true) : IntrinsicOwn.Reads h i k v := by
  unfold has at ok
  cases hit : ((visible h).node i).bind (fun o => o.own k) with
  | none => rw [hit] at ok; cases ok
  | some d =>
    obtain ⟨_,node,attr⟩ := Assign.bind_some_iff.mp hit
    rw [hit] at ok
    cases d with
    | accessor => cases ok
    | data x =>
      have eq : x = v := of_decide_eq_true ok
      cases eq
      exact IntrinsicOwn.reads node attr

def available (h : H) :=
  has (visible h) 0 (key "prototype") (.object 1) &&
  has (visible h) 1 (key "toJSON") (.object 11) &&
  decide (h.node 11 = some DateHintRealm.fn) &&
  has (visible h) 3 (key "call") (.object 4)

theorem ready {h} (ok : available h = true) :
    DateJSONRealm.Method.json.reads h ∧ DateJSONRealm.Invocable h := by
  rw [available,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨⟨own ok.1.1.1,(fun bad => by cases bad),own ok.1.1.2,rfl⟩,rfl,?_⟩
  have fn : h.node 11 = some DateHintRealm.fn := of_decide_eq_true ok.1.2
  have method := ok.2
  unfold has at method
  cases hit : ((visible h).node 3).bind (fun o => o.own (key "call")) with
  | none => rw [hit] at method; cases method
  | some d =>
    obtain ⟨_,node,attr⟩ := Assign.bind_some_iff.mp hit
    rw [hit] at method
    cases d with
    | accessor => cases method
    | data x =>
      have eq : x = .object 4 := of_decide_eq_true method
      cases eq
      exact fun _ => ⟨_,Search.parent fn rfl rfl (.own node attr),.data⟩

def constructorId (test : Bool) : ObjectId := if test then 21 else 6

def materialize (h : H) : Objects.Completion V → Option (ObjectId × H)
  | .typeError => some (h.allocate (DateRealm.errorObject DateJSONRealm.realm))
  | .throwValue (.object i) => some (i,h)
  | _ => none

def observe (test : Bool) (c : Objects.Completion V) (h : H) : Option H := do
  let (i,t) ← materialize h c
  let out ← read t i (key "constructor") (.object i)
  guard (decide (out.1 = .normal (.object (constructorId test))))
  return out.2

inductive Materialized (h : H) : Objects.Completion V → ObjectId → H → Prop where
  | thrown : Materialized h (.throwValue (.object i)) i h
  | error : h.node i = none → t.node i = some (DateRealm.errorObject DateJSONRealm.realm) →
      t = (h.allocate (DateRealm.errorObject DateJSONRealm.realm)).2 →
      Materialized h .typeError i t

theorem materialized {h c i t} : materialize h c = some (i,t) → Materialized h c i t := by
  intro ok
  cases c with
  | normal => cases ok
  | typeError =>
    cases ok
    exact .error (h.allocate_fresh (DateRealm.errorObject DateJSONRealm.realm)) (h.node_allocate _) rfl
  | throwValue x => cases x with
    | object => cases ok; exact .thrown
    | _ => cases ok

def Caught (test : Bool) (c : Objects.Completion V) (h u : H) :=
  ∃ i t, Materialized h c i t ∧ Get getter t i (key "constructor") (.object i) 4
    (.normal (.object (constructorId test)),u)

theorem caught {test c h u} (ok : observe test c h = some u) : Caught test c h u := by
  unfold observe at ok
  obtain ⟨⟨i,t⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨tag,after⟩,got,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨yes,eq⟩ := DescriptorScripts.guard_then.mp rest
  have value : tag = .normal (.object (constructorId test)) := of_decide_eq_true yes
  cases value
  cases eq
  exact ⟨_,_,materialized made,read_get got⟩

end JsProof.Test262.DateJSONCall
