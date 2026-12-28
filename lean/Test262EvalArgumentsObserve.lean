import Test262EvalArgumentsEffects

/-!
Pass conditions check values at both lexical sites and exact public counts. The assertion for a failing argument reads the thrown object's inherited constructor rather than looking at an error tag. A successful entry with a first string requires an actual complete inner assignment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalArguments
open Values (Text Datum Number)
open Objects (ObjectId Heap)
open Objects.CallSequence (Argument Action single collect Collected)
open GeneratorMeta (V unpack repack ascii num)
open EvalResult (Engine Completion Site perform Performs perform_iff)

def uncallable : Objects.Calls Frame := fun _ _ _ h => (.typeError,h)

def caught (h : Store) (id : ObjectId) : Option Store := do
  let (.normal (.object 8),t) ←
    Objects.get uncallable h id (GeneratorMeta.key "constructor") (.object id) h.nodes.length | none
  pure t

theorem errorObserved {h id t} (yes : caught h id = some t) :
    Objects.Get uncallable h id (GeneratorMeta.key "constructor") (.object id)
      h.nodes.length (.normal (.object 8),t) := by
  obtain ⟨⟨r,u⟩,done,ok⟩ := unpack yes
  cases r with
  | normal v =>
    cases v with
    | object i =>
      split at ok
      · cases ok
        rename_i heq
        rw [heq] at done
        exact Objects.get_iff.mpr done
      · cases ok
    | _ => cases ok
  | _ => cases ok

def readBack (h : Store) (yes : Prop) [Decidable yes] : Option Store := do
  guard yes
  pure h

theorem confirmed {h t yes} [Decidable yes] (ok : readBack h yes = some t) :
    h = t ∧ yes := by
  obtain ⟨_,valid,ok⟩ := unpack ok
  cases ok
  by_cases proof : yes
  · exact ⟨rfl,proof⟩
  · simp only [guard,proof] at valid
    cases valid

def observe (h : Store) : Program → Answer → Option Store
  | .abrupt,.evaluated (.thrown (.object i)) => caught h i
  | .empty,.evaluated (.normal .undef) => some h
  | .first _ _ n,.evaluated (.normal _) => readBack h (h.extra.globalX = some (num n))
  | .exhausted count,.evaluated (.normal .undef) => readBack h (h.extra.calls = count)
  | .scope _ _ _ n after count,.evaluated (.normal _) =>
    readBack h (h.extra.localX = some (num n) ∧ h.extra.globalX = some (text after) ∧
      h.extra.calls = count)
  | _,_ => none

def run (strict : Bool) (p : Program) : Option Store := do
  let (out,h) ← invoke strict p
  observe h p out

def Runs (strict : Bool) (p : Program) (t : Store) :=
  ∃ out h, Entered engine true strict (start strict p.env) p.args out h ∧
    observe h p out = some t

theorem run_iff {strict p t} : run strict p = some t ↔ Runs strict p t := by
  constructor
  · intro ok
    obtain ⟨⟨out,h⟩,done,ok⟩ := unpack ok
    exact ⟨out,h,beginEval_iff.mp done,ok⟩
  · rintro ⟨out,h,done,ok⟩
    exact repack (beginEval_iff.mpr done) ok

theorem firstSource {strict h args out u x xs t}
    (all : Collected h [] args (.normal (text x::xs),t))
    (done : Entered engine true strict h args out u) : ∃ n, decoded x n := by
  have code := beginEval_iff.mpr done
  rw [beginEval,Objects.CallSequence.collect_iff.mpr all] at code
  change (do
    let (c,s) ← perform engine true ⟨strict,true⟩ (text x) t
    pure (Answer.evaluated c,s)) = _ at code
  obtain ⟨⟨c,s⟩,ok,_⟩ := unpack code
  cases perform_iff.mp ok with
  | identity skip => cases skip
  | invalid eq _ bad | empty eq _ bad =>
    obtain ⟨_,eq,_⟩ := EvalResult.Inner.decoded bad
    cases eq
  | complete eq _ source step =>
    cases eq
    obtain ⟨_,eq,_⟩ := EvalResult.Inner.decoded source
    cases eq
    rename_i p _ _ _ _
    cases p with
    | store slot n =>
      cases slot with
      | varX => exact ⟨n,source⟩
      | varY => cases step
    | _ => cases step

end JsProof.Test262.EvalArguments
