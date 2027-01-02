import JModelLiteralInstall

/-!
Expose the final heap alongside the exact Script result. Process
assertions from left to right, retaining their values and order.
A failed check prevents any observation of the remaining suffix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.LiteralPlan
open Test262 LiteralMethod Flow.Linear AsyncMachine
open Objects (ObjectId)
open GeneratorMeta (key)

abbrev Report := LiteralMethod.Result

def packed (r : Report) := (r,r.heap)

def record (checks : List Probe) : Task Report :=
  .read fun h => .done (result h checks)

def finishWith (slot : Option V) : Task Report := .read fun h => .done ⟨h,slot,[]⟩

def fresh : Task ObjectId := emit fun h => h.allocate LiteralMethod.fresh

def saveAs (name : String) (v : V) : Task Unit := emit fun h => ((),save h name v)

def dataProperty (id : ObjectId) (name : String) (v : V) : Task Unit :=
  define id (key name) (.full (.fresh v))

theorem data_eq (id : ObjectId) (name : String) (v : V) (h : Store) :
    effect (dataProperty id name v) h = (data h id (key name) v).map (Prod.mk ()) :=
  define_eq _ _ _ _

def verify : List Probe → Task (List Probe)
  | [] => .done []
  | p::ps => insist p.test ((verify ps).bind fun rest => .done (p::rest))

theorem verified {checks log : List Probe} {h t : Store} :
    Ends (verify checks) h log t ↔
      matchesAll checks = true ∧ log = checks ∧ h = t := by
  induction checks generalizing log h t with
  | nil =>
    rw [verify,relation,Flow.Runs.done_iff]
    exact ⟨fun x => ⟨rfl,x.1.symm,x.2⟩,fun x => ⟨x.2.1.symm,x.2.2⟩⟩
  | cons p ps ih =>
    rw [verify,AsyncMachine.checked,AsyncMachine.bind,matchesAll,Bool.and_eq_true]
    constructor
    · rintro ⟨head,_,_,more,last⟩
      obtain ⟨tail,rfl,rfl⟩ := ih.mp more
      cases relation.mp last
      exact ⟨⟨head,tail⟩,rfl,rfl⟩
    · rintro ⟨⟨head,tail⟩,rfl,rfl⟩
      exact ⟨head,_,_,ih.mpr ⟨tail,rfl,rfl⟩,relation.mpr .done⟩

theorem sequence_checks {checks log : List Probe} {h t : Store} :
    Ends (verify checks) h log t ↔
      (∀ p ∈ checks, Probe.Holds p) ∧ log = checks ∧ h = t := by
  rw [verified,every]

theorem refused {p : Probe} (bad : ¬ p.Holds) (before after : List Probe)
    (h t : Store) (log : List Probe) :
    ¬ Ends (verify (before ++ p :: after)) h log t := by
  intro ran
  exact bad ((sequence_checks.mp ran).1 _ (List.mem_append_right _ (.head _)))

end JsProof.JSCert.Registered.LiteralPlan
