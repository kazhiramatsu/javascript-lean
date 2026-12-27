import Test262ObjectLocaleRun

/-!
The receiver supplied to Invoke is preserved across both the property
getter and method call. Ordinary functions then apply their own this
binding rules. The helper and empty enumeration have explicit witnesses.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLocale
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
variable {h t : World} {v : V} {s : Text} {k : Key}

def Called (h : World) (locale : Bool) (source : Receiver) (out : Response) : Prop :=
  ready h = true ∧
    let (value,u) := receiver h source
    match source with
    | .explicit _ =>
      locale = true ∧ Invocation.Invoked inner u value stringKey [] out
    | _ => Invocation.Invoked outer u value (if locale then localeKey else stringKey) [] out

theorem method_iff {locale : Bool} {source : Receiver} {out : Response} :
    methodCall h locale source = some out ↔ Called h locale source out := by
  unfold methodCall Called
  constructor
  · intro ok
    obtain ⟨_,ready,ok⟩ := unpack ok
    refine ⟨guarded ready,?_⟩
    cases source with
    | explicit =>
      obtain ⟨_,chosen,ok⟩ := unpack ok
      exact ⟨guarded chosen,Invocation.invoke_iff.mp ok⟩
    | _ => exact Invocation.invoke_iff.mp ok
  · rintro ⟨method,called⟩
    refine repack (x := ()) ?_ ?_
    · rw [method]; rfl
    cases source with
    | explicit =>
      obtain ⟨rfl,called⟩ := called
      exact Invocation.invoke_iff.mpr called
    | _ => exact Invocation.invoke_iff.mpr called

theorem inner_receiver {result : V} (ran : Invocation.locale inner h v =
    some (.normal result,t)) :
    ∃ i boxed method next,
      Lineage.coerce realm h v = some (.normal i,boxed) ∧
      Get call boxed i stringKey v boxed.nodes.length (.normal (.object method),next) ∧
      callable next method = true ∧ stringCall next method v [] = some (.normal result,t) := by
  obtain ⟨i,boxed,method,next,obj,found,live,called⟩ :=
    Invocation.success (Invocation.invoke_iff.mp ran)
  exact ⟨i,boxed,method,next,obj,get_iff.mpr found,live,called⟩

theorem explicit_nullish (active : ready h = true) (bad : Lineage.Nullish v) :
    methodCall h true (.explicit v) = some (.typeError,h) :=
  method_iff.mpr ⟨active,rfl,.failed (.nullish bad)⟩

theorem strict_binding (strict : h.extra.strict = true) (v : V) :
    bindThis h v = some (v,h) := by rw [bindThis,strict]; rfl

theorem sloppy_boolean (sloppy : h.extra.strict = false) (b : Bool) :
    ∃ t, bindThis h (flag b) = some (.object h.nodes.length,t) ∧
      h.node h.nodes.length = none ∧ t.node h.nodes.length = some {prototype := some booleanId} := by
  rw [bindThis,sloppy]
  exact ⟨_,rfl,h.allocate_fresh blank,h.node_allocate {prototype := some booleanId}⟩

theorem all_at {ks : List Key} {f : Key → Bool} (all : ks.all f = true) (mem : k ∈ ks) :
    f k = true := by
  induction mem with
  | head => rw [List.all_cons,Bool.and_eq_true] at all; exact all.1
  | tail _ _ ih => rw [List.all_cons,Bool.and_eq_true] at all; exact ih all.2

theorem no_keys {n i : Nat} (silent : quiet h n (some i) = true) :
    ¬ Properties.Enumerates h i k := by
  induction n generalizing i with
  | zero => cases silent
  | succ n ih =>
    intro visited
    cases visited with
    | own node own shown =>
      rw [quiet,node] at silent
      dsimp only at silent
      rw [Bool.and_eq_true] at silent
      have member := (Object.mem_ownKeys _ _).mpr (by rw [own]; rfl)
      have absent := all_at silent.1 member
      rw [hidden,own,Option.any,shown] at absent
      cases absent
    | parent node _ parent later =>
      rw [quiet,node] at silent
      dsimp only at silent
      rw [Bool.and_eq_true] at silent
      have rest := silent.2
      rw [parent] at rest
      exact ih rest later

theorem write_probe (ok : frozen h v = true) :
    ∃ old, old ≠ v ∧ Properties.WriteProbe call h localeId lengthKey old v false h := by
  rw [frozen] at ok
  cases node : h.node localeId with
  | none => rw [node] at ok; cases ok
  | some o =>
    rw [node] at ok
    dsimp only [Option.bind] at ok
    cases own : o.own lengthKey with
    | none => rw [own] at ok; cases ok
    | some d =>
      rw [own] at ok
      cases d with
      | accessor => cases ok
      | data old w e c =>
        cases w <;> cases e <;> cases c <;> try cases ok
        have ne : old ≠ v := of_decide_eq_true ok
        have diff : Properties.same old v = false :=
          Bool.eq_false_iff.mpr (fun eq => ne ((Properties.same_iff _ _).mp eq))
        exact ⟨old,ne,h,old,⟨_,.own node own,.readonly⟩,
          ⟨_,.own node own,.data⟩,diff,.inr ⟨rfl,rfl⟩⟩
end JsProof.Test262.ObjectLocale
