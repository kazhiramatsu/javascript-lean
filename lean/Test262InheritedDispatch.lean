import Test262InheritedConstruction

/-! A call can proceed only when the unshadowed descriptor resolves
to the requested standard method on Array.prototype. Neither the
holder nor the intermediate array is substituted for the receiver. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.InheritedScripts
open Objects ArrayCallback CallbackScripts

variable {h t : Realm} {m : Method} {i : ObjectId} {functions : Table}
  {d : Dispatch} {result : Outcome CallbackScripts.State V}

def Resolves (h : Realm) (m : Method) (i : ObjectId) : Prop :=
  SearchEffects.lookup h "f" = some (.object i) ∧ i ≠ ArrayScripts.arrayProto ∧
    Arrays.Classifies brands h (.object i) (.normal false) ∧
    Search h i (key m) h.nodes.length (some (methodSlot m))

theorem resolve_iff : resolve h m = some i ↔ Resolves h m i := by
  constructor
  · intro ok
    obtain ⟨v,hit,test⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | object j =>
      dsimp only at test
      split at test
      · next yes =>
        cases test
        exact ⟨hit,yes.1,brand_iff.mp yes.2.1,search_iff.mpr yes.2.2⟩
      · cases test
    | _ => cases test
  · rintro ⟨hit,other,ord,path⟩
    rw [resolve,hit]
    exact ite_eq_left ⟨other,brand_iff.mpr ord,path.run⟩

theorem Resolves.get (linked : Resolves h m i) :
    Get noCalls h i (key m) (.object i) h.nodes.length (.normal (.object (methodId m)),h) :=
  ⟨_,linked.2.2.2,.data⟩

theorem Resolves.owner (linked : Resolves h m i) :
    ∃ o, h.node ArrayScripts.arrayProto = some o ∧ o.own (key m) = some (descriptor m) :=
  linked.2.2.2.owner

theorem Resolves.inherited {o : Object} (linked : Resolves h m i) (entry : h.node i = some o) :
    o.own (key m) = none := by
  cases own : o.own (key m) with
  | none => rfl
  | some desc =>
    have here : Search h i (key m) 1 (some ⟨i,desc⟩) := .own entry own
    have same := Option.some.inj (here.deterministic linked.2.2.2)
    exact False.elim (linked.2.1 (congrArg Found.owner same))

def Dispatched (functions : Table) (h : Realm) (d : Dispatch)
    (result : Outcome CallbackScripts.State V) : Prop :=
  ∃ i args start trace,
    Resolves h d.method i ∧
    SearchEffects.evalList SearchEffects.Input.eval h d.args = some (args,start) ∧
    Executes (CallbackScripts.ops functions) start (arguments d.method (.object i) args) trace ∧
    trace.events.length ≤ SearchScripts.budget ∧ (trace.result,trace.heap) = result

theorem dispatch_iff : d.eval functions h = some result ↔ Dispatched functions h d result := by
  constructor
  · intro ok
    obtain ⟨⟨req,start⟩,requested,ran⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨i,found,tail⟩ := Assign.bind_some_iff.mp requested
    obtain ⟨⟨args,t⟩,evaluated,eq⟩ := Assign.bind_some_iff.mp tail
    cases eq
    obtain ⟨trace,ordered,room,same⟩ := invoke_iff.mp ran
    exact ⟨i,args,_,trace,resolve_iff.mp found,evaluated,ordered,room,same⟩
  · rintro ⟨i,args,start,trace,linked,evaluated,ordered,room,same⟩
    have req : d.request h = some (arguments d.method (.object i) args,start) :=
      Assign.bind_some_iff.mpr ⟨_,resolve_iff.mpr linked,
        Assign.bind_some_iff.mpr ⟨_,evaluated,rfl⟩⟩
    exact Assign.bind_some_iff.mpr ⟨_,req,invoke_iff.mpr ⟨trace,ordered,room,same⟩⟩

theorem Dispatched.deterministic {other : Outcome CallbackScripts.State V}
    (left : Dispatched functions h d result) (right : Dispatched functions h d other) :
    result = other := Option.some.inj ((dispatch_iff.mpr left).symm.trans (dispatch_iff.mpr right))

theorem Dispatched.original (called : Dispatched functions h d result) :
    ∃ i, SearchEffects.lookup h "f" = some (.object i) ∧
      Arrays.Classifies brands h (.object i) (.normal false) ∧
      Get noCalls h i (key d.method) (.object i) h.nodes.length
        (.normal (.object (methodId d.method)),h) ∧
      ∃ req : Request, ∃ start trace, req.receiver = Objects.Value.object i ∧
        Executes (CallbackScripts.ops functions) start req trace ∧ (trace.result,trace.heap) = result := by
  obtain ⟨i,args,start,trace,linked,_,steps,_,same⟩ := called
  refine ⟨i,linked.1,linked.2.2.1,linked.get,_,_,_,?_,steps,same⟩
  cases args <;> rfl

end JsProof.Test262.InheritedScripts
