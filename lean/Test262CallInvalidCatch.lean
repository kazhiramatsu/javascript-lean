import Test262CallInvalidDispatch

/-!
Global var declarations are hoisted for all try blocks before any initializers. Catch entry materializes an ordinary TypeError at the throw site, retaining arbitrary thrown values including ReferenceError objects. Success requires a real abrupt completion and an actual positive @@hasInstance check, for each attempt.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallInvalid
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object Outcome Completion)
open Objects.CallSequence (Argument Action dispatch single collect)
open RelationOrder (Store State)
open GeneratorMeta (unpack repack)

def caught (out : Outcome State V) : Option (V × Store) :=
  RelationOrder.catchValue (out.map (fun _ => false))

theorem required {ans h v t} (ok : caught (ans,h) = some (v,t)) :
    (ans = .typeError ∧ h.node h.nodes.length = none ∧ v = .object h.nodes.length ∧
      t.node h.nodes.length = some {prototype := some 16}) ∨
      (ans = .throwValue v ∧ t = h) := by
  cases ans with
  | normal => cases ok
  | typeError =>
    cases ok
    exact .inl ⟨rfl,h.allocate_fresh {prototype := some 16},rfl,h.node_allocate {prototype := some 16}⟩
  | throwValue => cases ok; exact .inr ⟨rfl,rfl⟩

def attempt (h : Store) (a : Attempt) : Option Store := do
  let out ← trigger h a
  let (v,t) ← caught out
  RelationOrder.handler v t (.error a.errorName)

def Accepted (h : Store) (a : Attempt) (u : Store) :=
  ∃ out v t id, Triggered h a out ∧ caught out = some (v,t) ∧
    RelationOrder.root a.errorName = some id ∧
    RelationOrder.instanceOps.Applied t v (.object id) (.normal true,u)

theorem handler {v t u x} :
    RelationOrder.handler v t (.error x) = some u ↔
    ∃ id, RelationOrder.root x = some id ∧
      RelationOrder.instanceOps.Applied t v (.object id) (.normal true,u) := by
  constructor
  · intro ok
    obtain ⟨i,id,ok⟩ := unpack ok
    obtain ⟨⟨r,s⟩,instanceStep,ok⟩ := unpack ok
    cases r with
    | normal b =>
      cases b with
      | false => cases ok
      | true => cases ok; exact ⟨i,id,RelationOrder.InstanceOps.run_iff.mp instanceStep⟩
    | _ => cases ok
  · rintro ⟨i,root,done⟩
    exact repack root (repack (RelationOrder.InstanceOps.run_iff.mpr done) rfl)

theorem attempt_iff {h a u} : attempt h a = some u ↔ Accepted h a u := by
  constructor
  · intro ok
    obtain ⟨out,ran,ok⟩ := unpack ok
    obtain ⟨⟨v,t⟩,entered,ok⟩ := unpack ok
    obtain ⟨i,root,matched⟩ := handler.mp ok
    exact ⟨out,v,t,i,trigger_iff.mp ran,entered,root,matched⟩
  · rintro ⟨out,v,t,i,ran,entered,root,matched⟩
    exact repack (trigger_iff.mpr ran) (repack entered (handler.mpr ⟨i,root,matched⟩))

def prepare (strict : Bool) (p : Program) : Store :=
  let h := RelationOrder.initial (!strict)
  if p.any (fun a => a.init.isSome) then RelationOrder.bind h "x" .undef else h

theorem hoisted {p : Program} {a : Attempt} (has : a ∈ p) (initialized : a.init.isSome = true)
    (strict : Bool) : RelationOrder.lookup (prepare strict p) "x" = some .undef := by
  have yes : p.any (fun a => a.init.isSome) = true := by
    induction p with
    | nil => cases has
    | cons b rest ih =>
      rw [List.any_cons,Bool.or_eq_true]
      cases has with
      | head => exact .inl initialized
      | tail _ member => exact .inr (ih member)
  rw [prepare]
  dsimp only
  rw [ite_eq_left yes,RelationOrder.binding]

def run (strict : Bool) (p : Program) := ComputedAccess.fold attempt (prepare strict p) p

def Runs (strict : Bool) (p : Program) (last : Store) :=
  ComputedAccess.Steps Accepted (prepare strict p) p last

theorem run_iff {strict p last} : run strict p = some last ↔ Runs strict p last :=
  ComputedAccess.fold_iff attempt_iff

theorem every {strict p last a} (ok : Runs strict p last) (member : a ∈ p) :
    ∃ h out v t u id, Triggered h a out ∧ (out.1 = .typeError ∨ out.1 = .throwValue v) ∧
    caught out = some (v,t) ∧ RelationOrder.root a.errorName = some id ∧
    RelationOrder.instanceOps.Applied t v (.object id) (.normal true,u) := by
  obtain ⟨h,u,⟨ans,s⟩,v,t,id,ran,entered,root,matched⟩ := ComputedAccess.Steps.each ok member
  refine ⟨h,(ans,s),v,t,u,id,ran,?_,entered,root,matched⟩
  rcases required entered with m|m
  · exact .inl m.1
  · exact .inr m.1

end JsProof.Test262.CallInvalid
