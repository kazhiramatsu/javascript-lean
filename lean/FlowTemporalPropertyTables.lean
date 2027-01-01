import FlowTemporalPropertySequence

/-!
The executable helper checks the intrinsic name and arity independently
of the supplied statement. VerifiedFor retains matching and execution,
so the reverse implication from it is stated only for validated tables.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPropertyComposition
open Values Objects Properties
open TemporalMetadata (Observed)
open PropertyComposition (Invocation Code seq seq_iff expect_step)
open Flow.ObjectEffect (require lift normal inspect)
open Flow (Runs)

variable {S : Type} {sys : Flow.System (Heap S) Invocation Unit}
  {call : Calls S} {h t u : Heap S} {o : Object} {i fn : ObjectId}
  {r : Option TemporalMetadata.Read} {site : Site} {s : Statement}
  {table : Table} {tables : Statement → Table} {p : TemporalMetadata.Program}

def valid (table : Table) : Bool :=
  table.all fun m => m.decodes && decide (m.length ≤ 2^53)

theorem valid_branch {name key : String}
    {left : name = key → Table} {right : name ≠ key → Table}
    (yes : ∀ he, valid (left he) = true) (no : ∀ hn, valid (right hn) = true) :
    valid (dite (name = key) left right) = true := by
  by_cases hit : name = key
  · rw [dite_eq_left hit]; exact yes _
  · rw [dite_eq_right hit]; exact no _

theorem valid_entry {m : Method} (member : m ∈ table) (good : valid table = true) :
    m.decodes = true ∧ m.length ≤ 2^53 := by
  induction member with
  | head =>
    rw [valid,List.all_cons,Bool.and_eq_true] at good
    obtain ⟨name,size⟩ := Bool.and_eq_true _ _ |>.mp good.1
    exact ⟨name,of_decide_eq_true size⟩
  | tail _ _ ih =>
    rw [valid,List.all_cons,Bool.and_eq_true] at good
    exact ih good.2

theorem validated (good : valid table = true)
    (hit : Properties.lookup table s = some site) :
    site.entry.decodes = true ∧ site.entry.length ≤ 2^53 :=
  valid_entry (lookup_site hit).1 good

def FileFor (tables : Statement → Table) (program : TemporalMetadata.Program) : Prop :=
  Universal (tables program.descriptor) program.descriptor program.initial

theorem some_iff :
    (Properties.lookup table s).any (fun site => TemporalMetadata.before s site r) = true ↔
      ∃ site, Properties.lookup table s = some site ∧ Observed s site r := by
  cases hit : Properties.lookup table s with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,bad,_⟩; cases bad
  | some p =>
    constructor
    · intro ok; exact ⟨p,rfl,before_iff.mp ok⟩
    · rintro ⟨_,eq,ok⟩; cases eq; exact before_iff.mpr ok

theorem checkFor_iff : TemporalMetadata.checkFor tables p = true ↔ FileFor tables p := by
  unfold TemporalMetadata.checkFor FileFor
  rw [Bool.and_eq_true,Statement.check_iff,some_iff,universal_iff,PropertyComposition.normal_iff]

theorem verifiedFor_iff (good : valid (tables p.descriptor) = true) :
    FileFor tables p ↔ TemporalMetadata.VerifiedFor tables p := by
  constructor
  · intro file
    exact TemporalMetadata.verifiedFor tables (checkFor_iff.mpr file)
  · rintro ⟨site,hit,member,slot,seen,attrs,exec⟩
    obtain ⟨name,size⟩ := validated good hit
    exact universal_iff.mpr ⟨PropertyComposition.normal_iff.mpr
      ⟨site,hit,member,slot,name,size,attrs,exec⟩,site,hit,seen⟩

theorem complete (ok : FileFor tables p)
    (hit : Properties.lookup (tables p.descriptor) p.descriptor = some site)
    (node : h.node i = some o) (own : o.own p.descriptor.key = some (site.descriptor fn)) :
    Trace call (tables p.descriptor) h p.descriptor i p.initial [⟨p.descriptor,i,fn⟩] t ↔
      t = h.setNode i (o.erase p.descriptor.key) := by
  refine ⟨frame node own,?_⟩
  intro expected
  obtain ⟨_,selected,all⟩ := ok
  cases Option.some.inj (hit.symm.trans selected)
  cases expected
  exact all S call h i fn o node own

end JsProof.Test262.TemporalPropertyComposition
