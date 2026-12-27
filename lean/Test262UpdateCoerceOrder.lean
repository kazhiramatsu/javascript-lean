import Test262UpdateCoerceRun

/-!
Expose the exact conversion order underneath update. A normal write
never supplies the abrupt completion observed by a catch clause.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UpdateCoerce
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Update (Operation)

open Objects.Compound (chain Flow chain_iff afterPrimitive)
open Conversion (ordinary Ordinary Attempts)

theorem associate {A B C : Type}
    (first : Option (Outcome State A)) (f : A → World → Option (Outcome State B))
    (g : B → World → Option (Outcome State C)) :
    chain (chain first f) g = chain first (fun x t => chain (f x t) g) := by
  cases first with
  | none => rfl
  | some pair => obtain ⟨c,h⟩ := pair; cases c <;> rfl

variable {i : Install} {op : Operation} {h t : World} {s : Shape} {v : V}
    {out : Outcome State V}

def Install.UpdateDone (i : Install) (op : Operation) (old : V) (h : World)
    (out : Outcome State V) : Prop :=
  ∃ new, Objects.Update.adjust i.actions.sum op.dir old = some new ∧
    (ObjectBox.lookup h "object").isSome = true ∧
    out = (.normal (op.returned old new),put h "object" new)

theorem commit_iff : Objects.Update.commit i.actions op h (.cell "object") v = some out ↔
    i.UpdateDone op v h out := by
  rw [Objects.Update.commit_iff]
  constructor
  · rintro ⟨new,adjust,done⟩
    change Flow (Compound.write h "object" new) _ out at done
    cases existsCell : (ObjectBox.lookup h "object").isSome with
    | false => rw [Compound.write,existsCell] at done; cases done <;> contradiction
    | true =>
      rw [Compound.write,existsCell] at done
      cases done with
      | failed bad | thrown bad => cases bad
      | normal set status =>
        cases set
        exact ⟨new,adjust,existsCell,status.symm⟩
  · rintro ⟨new,adjust,existsCell,rfl⟩
    refine ⟨new,adjust,.normal (x := ()) (t := put h "object" new) ?_ rfl⟩
    change Compound.write h "object" new = _
    rw [Compound.write,existsCell]; rfl

def Install.Ordered (i : Install) (op : Operation) :=
  Flow (ordinary i.ops i.heap i.receiver .number) fun value w =>
    Flow (afterPrimitive i.actions.arithmetic .sub w value) (i.UpdateDone op)

theorem ordered_iff (setup : s.install h = some i)
    (noHook : ObjectBox.read i.heap i.receiver (.symbol 11) = some .undef) :
    Objects.Update.Executes i.actions op i.heap out ↔ i.Ordered op out := by
  have absent : i.ops.get i.heap i.receiver (.symbol 11) = some (.normal .undef,i.heap) :=
    repack noHook rfl
  have plain : Conversion.Exotic.run i.ops 11 i.heap (some .number) (.object i.receiver) =
      ordinary i.ops i.heap i.receiver .number := by
    rw [Conversion.Exotic.run,Conversion.Exotic.fromObject,absent]
    rfl
  obtain ⟨resolve,read⟩ := retained setup
  rw [← Objects.Update.run_iff,Objects.Update.run,resolve]
  dsimp only [chain,Option.bind,Outcome.bind]
  rw [read]
  change chain (chain (Conversion.Exotic.run i.ops 11 i.heap (some .number) (.object i.receiver))
      (fun p s => afterPrimitive i.actions.arithmetic .sub s p))
      (fun old s => Objects.Update.commit i.actions op s (.cell "object") old) = some out ↔ _
  rw [plain,associate]
  exact chain_iff fun _ _ _ => chain_iff fun _ _ _ => commit_iff

theorem selected (ran : i.Ordered op (.normal v,t)) :
    ∃ primitive w old u new,
      (Attempts i.ops i.heap i.receiver Conversion.valueOfKey (.normal (some primitive),w) ∨
       ∃ fallback, Attempts i.ops i.heap i.receiver Conversion.valueOfKey (.normal none,fallback) ∧
         Attempts i.ops fallback i.receiver Conversion.toStringKey (.normal (some primitive),w)) ∧
      afterPrimitive i.actions.arithmetic .sub w primitive = some (.normal old,u) ∧
      Objects.Update.adjust i.actions.sum op.dir old = some new ∧
      v = op.returned old new ∧ t = put u "object" new := by
  cases ran with
  | normal converted next =>
    cases next with
    | normal numeric done =>
      obtain ⟨new,adjust,_,result⟩ := done
      cases result
      exact ⟨_,_,_,_,new,(Conversion.ordinary_iff.mp converted).accepted,numeric,adjust,rfl,rfl⟩

theorem abrupt {status : Objects.Completion V} (ran : i.Ordered op (status,t))
    (bad : ∀ x, status ≠ .normal x) :
    Ordinary i.ops i.heap i.receiver .number (status,t) ∨
    ∃ primitive w, Ordinary i.ops i.heap i.receiver .number (.normal primitive,w) ∧
      afterPrimitive i.actions.arithmetic .sub w primitive = some (status,t) := by
  cases ran with
  | failed failed | thrown failed => exact .inl (Conversion.ordinary_iff.mp failed)
  | normal converted next =>
    cases next with
    | failed failed | thrown failed =>
      exact .inr ⟨_,_,Conversion.ordinary_iff.mp converted,failed⟩
    | normal _ done =>
      obtain ⟨_,_,_,result⟩ := done
      exact False.elim (bad _ (congrArg Prod.fst result))
end JsProof.Test262.UpdateCoerce
