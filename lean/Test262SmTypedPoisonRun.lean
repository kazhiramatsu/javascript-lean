import Test262SmTypedPoisonRegion

/-!
The stored poison is callable. The sort entry performs the IsCallable check first. Each admitted method then fails ValidateTypedArray on the original view, before there is any chance to invoke the callback. Track each distinct error allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedPoison
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrayStates (Layout callbackId)
open TypedArrayBrands (Entry)
open TryCatch (World)


open TypedArrayStates (inherited_method validate_first sort_first detached)
open TypedArrayBrands (resolve comparatorOK)

def Arguments.values : Arguments → List V
  | .empty => []
  | .one => [.object callbackId]
  | .twice => [.object callbackId,.object callbackId]

theorem callable (l : Layout) (a : Arguments) :
    comparatorOK (l.store .detached) a.values = true := by cases a <;> rfl

inductive Event where
  | lookup (name : String)
  | compare (args : List V)
  | validate
  | enter (body : Body)

def order (p : Probe) (e : Entry) :=
  Event.lookup p.name :: (if e.route = .comparator then [Event.compare p.args.values] else []) ++
    [Event.validate]

def allowed (e : Entry) := decide (e.route = .validate ∨ e.route = .comparator)
def safe (p : Probe) := (resolve .prototype p.name).any allowed

structure Early (l : Layout) (p : Probe) (e : Entry) : Prop where
  resolved : resolve .prototype p.name = some e
  route : e.route = .validate ∨ e.route = .comparator
  method : TypedArrayDetach.Method l p.name p.args.values e
  first : e.route = .comparator → comparatorOK (l.store .detached) p.args.values = true
  raised : TypedArrayBrands.call (l.store .detached) (.object e.id) target p.args.values =
    some (.fail .bounds)

theorem safe_iff {p} (l : Layout) : safe p = true ↔ ∃ e, Early l p e := by
  unfold safe
  constructor
  · intro ok
    cases hit : resolve .prototype p.name with
    | none => rw [hit] at ok;cases ok
    | some e =>
      rw [hit] at ok
      have route : e.route = .validate ∨ e.route = .comparator := of_decide_eq_true ok
      have method := inherited_method hit l .detached p.args.values
      refine ⟨e,hit,route,method,fun _ => callable l p.args,?_⟩
      rw [method.2]
      rcases route with a|a
      · rw [a]
        exact validate_first (detached l)
      · rw [a]
        exact sort_first (detached l) (callable l p.args)
  · rintro ⟨e,entry⟩
    rw [entry.resolved]
    exact decide_eq_true entry.route

inductive Series (l : Layout) :
    List Probe → World → World → List Event → Prop where
  | done : Series l [] h h []
  | next : Early l p e → Checked .typeError h m → Series l ps m t tail →
      Series l (p::ps) h t (order p e ++ tail)

theorem series_iff {ps : List Probe} {h} (l : Layout) (ready : Ready h) :
    ps.all safe = true ↔ ∃ t tr, Series l ps h t tr := by
  induction ps generalizing h with
  | nil => exact ⟨fun _ => ⟨_,_,.done⟩,fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,safe_iff l]
    constructor
    · rintro ⟨⟨_,head⟩,tail⟩
      obtain ⟨t,tr,rest⟩ := (ih (ready.after .typeError)).mp tail
      exact ⟨_,_,.next head (ready.checked _) rest⟩
    · rintro ⟨t,tr,all⟩
      cases all with
      | next first error tail =>
        have after := ready.after .typeError
        rw [← error.exactHeap] at after
        exact ⟨⟨_,first⟩,(ih after).mpr ⟨_,_,tail⟩⟩

theorem Series.size {l ps h t tr} (ok : Series l ps h t tr) :
    t.nodes.length = h.nodes.length + ps.length := by
  induction ok with
  | done => rfl
  | next _ caught _ ih =>
    rw [ih,caught.effects.1,List.length_cons,Nat.add_assoc,Nat.add_comm 1]

theorem Series.silent {l ps h t tr} (ok : Series l ps h t tr) (body : Body) :
    Event.enter body ∉ tr := by
  induction ok with
  | done => exact List.not_mem_nil
  | @next p e _ _ _ _ _ _ _ _ ih =>
    intro hit
    rcases List.mem_append.mp hit with bad|tail
    · unfold order at bad
      split at bad <;> simp at bad
    · exact ih tail

end JsProof.Test262.SmTypedPoison
