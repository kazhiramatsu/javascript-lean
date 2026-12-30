import Test262SmStrictGlobalCapture

/-!
Every request gets a fresh with object. The error projection is shared by all requests so a successful sequence retains prior errors and creates one new TypeError each time.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictGlobal
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open Objects.Compound.Env (Context Record Resolves resolve_iff)
open SmStrictSyntax (analyze Shape Decoded decoded_iff directive)


open SmStrictBehavior (Model Delivered transfers)
open SmStrictSyntax (Store Ready next)

def model (v : V) : Model Action Unit :=
  ⟨analyze wrapped,fun _ => false,fun a => firstStep a (realm v)⟩

def request (p : Program) (s : Text) : SmStrictBehavior.Request := ⟨p.code s,.raises⟩

def succeeded (v : V) (p : Program) (s : Text) :=
  match (model v).probe (request p s) with
  | some true => true
  | _ => false

structure Attempt (v : V) (p : Program) (s : Text) (a : Action) (h : Store) : Prop where
  exactCode : Decoded wrapped (p.code s) a
  captured : Resolved v
  readonly : Properties.Applied fresh (key "x") lock locked
  interrupted : Stops (realm v) a
  caught : Delivered (model v) (request p s) .typeError (realm v) h

theorem succeeded_iff {v p s h} (ok : Ready h) :
    succeeded v p s = true ↔ ∃ a, Attempt v p s a h := by
  have accept : succeeded v p s = true ↔ (model v).Checked (request p s) := by
    rw [← Model.correct]
    unfold succeeded
    cases (model v).probe (request p s) with
    | none => decide
    | some b => cases b <;> decide
  rw [accept]
  constructor
  · rintro ⟨a,c,t,decoded,actual,pass,_⟩
    have stop := stops v a
    have run : (model v).execute a = some (.typeError,realm v) := propagated stop
    cases Option.some.inj (actual.symm.trans run)
    exact ⟨a,decoded_iff.mp decoded,resolves _,factory_result.1,stop,transfers ok decoded run pass⟩
  · rintro ⟨a,hit⟩
    have body : (model v).read (request p s).code = some a := decoded_iff.mpr hit.exactCode
    have run : (model v).execute a = some (.typeError,realm v) := propagated hit.interrupted
    exact ⟨a,_,_,body,run,rfl,fun _ ready => transfers ready body run rfl⟩

inductive Steps (v : V) (p : Program) : List Text → Store → Store → Prop
  | done : Steps v p [] h h
  | step : Attempt v p s a h → Steps v p rest (next h) t → Steps v p (s::rest) h t

theorem all_iff (v : V) (p : Program) {h : Store} (ok : Ready h) (ss : List Text) :
    ss.all (succeeded v p) = true ↔ ∃ t, Steps v p ss h t := by
  induction ss generalizing h with
  | nil => exact ⟨fun _ => ⟨_,.done⟩,fun _ => rfl⟩
  | cons s ss ih =>
    rw [List.all_cons,Bool.and_eq_true,succeeded_iff ok,ih ok.after]
    constructor
    · rintro ⟨⟨a,t⟩,u,b⟩
      exact ⟨u,.step t b⟩
    · rintro ⟨_,hit⟩
      cases hit with
      | step a b => exact ⟨⟨_,a⟩,_,b⟩

theorem Steps.effects {v p ss h t} (hit : Steps v p ss h t) :
    t.nodes.length = h.nodes.length + ss.length ∧
    ∀ i o, h.node i = some o → t.node i = some o := by
  induction hit with
  | done => exact ⟨rfl,fun _ _ x => x⟩
  | step a _ ih =>
    have prior := SmStrictBehavior.preserved a.caught.2
    refine ⟨?_,fun _ _ x => ih.2 _ _ (prior.2 _ _ x)⟩
    rw [ih.1]
    change (SmStrictBehavior.after .typeError _).nodes.length + _ = _
    rw [prior.1,List.length_cons,Nat.add_assoc]
    exact congrArg (Nat.add _) (Nat.add_comm 1 _)

end JsProof.Test262.SmStrictGlobal
