import FlowAsyncElementsFields

/-! The field environment is retained by the callback. The executable
    setup and the declarative ready state select exactly the same
    environment, resolved labels, constructor and instance. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncElementsComposition
open Values Objects Classes Classes.ClassFlow
open Flow (Runs)

variable {h t u : Store}

def subject (q : Fields.Subject) : ProgramStep Fields.Env :=
  require q.decl.checked <|
    (bindings [] q.pre).bind fun env =>
      choose (Fields.resolveAll env q.fields) fun items =>
        Flow.ObjectEffect.normal (declaration 1 q.decl) fun _ =>
          fetch (fun s => Classes.lookup q.cls s.extra.classes) fun cls =>
            (fields true cls.ctor items).bind fun _ =>
              (instantiate env q.cls items q.localVar).bind fun _ => .done env

theorem At.declare {A : Type} (c : ClassDecl) {next : ProgramStep A}
    {op : Store → Option (A × Store)} (ok : ∀ s, At next s (op s)) :
    At (Flow.ObjectEffect.normal (ClassFlow.declaration 1 c) (fun _ => next)) h
      (do let (.normal (),s) ← Classes.declare (applyCode 1) h c | none
          op s) := by
  intro x t
  rw [Flow.ObjectEffect.normal_iff]
  constructor
  · rintro ⟨⟨⟩,s,seen,ran⟩
    exact following ((declaration_iff _ _).mp seen) ((ok s).mp ran)
  · intro final
    obtain ⟨⟨out,s⟩,seen,rest⟩ := Fields.splitBind final
    cases out with
    | normal item =>
      cases item
      exact ⟨(),_,(declaration_iff _ _).mpr seen,(ok s).mpr rest⟩
    | _ => cases rest

theorem subject_exact (q : Fields.Subject) : At (subject q) empty q.start := by
  unfold subject Fields.Subject.start
  apply At.require
  apply At.chain (bindings_exact _ _)
  intro env h
  apply At.choose
  intro items
  apply At.declare
  intro ready
  apply At.read
  apply At.choose
  intro cls
  apply Updates.next (fields_exact _ _ _)
  intro next
  apply Updates.next (instantiate_exact _ _ _ _)
  intro last
  exact At.done

theorem resolve_back {env : Fields.Env} {xs : List Fields.Item} {items : List Fields.Resolved}
    (ok : Fields.Resolution env xs items) : Fields.resolveAll env xs = some items := by
  induction ok with
  | done => rfl
  | step key ordinary value _ ih =>
    rw [Fields.resolveAll]
    have label : Fields.Label.resolve env _ = some _ :=
      following key (ite_eq_left ordinary)
    apply following label
    apply following value
    exact following ih rfl

theorem subject_iff {q : Fields.Subject} {env : Fields.Env} :
    Runs machine (subject q) empty env t ↔ q.Ready env t := by
  rw [subject_exact]
  constructor
  · exact Fields.Subject.ready
  · rintro ⟨checked,_,before,items,defined,cls,ready,pre,resolved,decl,found,applied,created⟩
    unfold Fields.Subject.start
    apply following (show guard _ = (some () : Option Unit) from
      by rw [guard,ite_eq_left checked]; rfl)
    apply following pre
    apply following (resolve_back resolved)
    apply following decl
    apply following found
    apply following (Fields.initialize_iff.mpr applied)
    exact following ((instantiate_exact _ _ _ _).mp (instantiate_iff.mpr created)) rfl

end JsProof.Test262.AsyncElementsComposition
