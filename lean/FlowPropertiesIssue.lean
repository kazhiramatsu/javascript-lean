import FlowPropertiesState

/-! Lookup uses only the path. Independent observations check the
    intrinsic's signature and the expected data descriptor. A request
    then runs the probe against the caller's heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false

namespace JsProof.Test262.PropertyComposition
open JsProof.Objects Properties
open Flow.ObjectEffect (lift normal inspect require normal_iff inspect_iff require_iff)
open Flow (Runs)

variable {S : Type} {sys : Flow.System (Heap S) Invocation Unit}
  {call : Calls S} {h t u : Heap S} {i : ObjectId} {k : Key}
  {old trial : Objects.Value} {w : Bool} {o : Object}

variable {s : Statement} {p : Site} {fn : ObjectId} {table : Table} {q : Invocation}

def expect (s : Statement) (p : Site) (fn : ObjectId) : Code S :=
  seq (require p.entry.decodes)
    (seq (require (decide (p.entry.length ≤ 2^53)))
    (seq (require (decide (s.writable = p.writable)))
    (seq (require (!s.enumerable))
    (seq (require s.configurable)
      (require (s.expects (p.original fn)))))))

theorem expect_step {b : Bool} {next : Code S} :
    Runs sys (seq (require b) next) h () t ↔ b = true ∧ Runs sys next h () t := by
  rw [seq_iff]
  constructor
  · rintro ⟨_,step,rest⟩
    obtain ⟨yes,rfl⟩ := require_iff.mp step
    exact ⟨yes,rest⟩
  · exact fun ⟨yes,rest⟩ => ⟨h,require_iff.mpr ⟨yes,rfl⟩,rest⟩

theorem expect_iff :
    Runs sys (expect s p fn) h () t ↔
      p.entry.decodes = true ∧ p.entry.length ≤ 2^53 ∧ Matches s p ∧ h = t := by
  rw [expect,expect_step,expect_step,expect_step,expect_step,expect_step,require_iff,
    decide_eq_true_eq,decide_eq_true_eq,Bool.not_eq_true']
  constructor
  · rintro ⟨name,size,writer,enumerable,configurable,value,rfl⟩
    refine ⟨name,size,⟨writer,enumerable,configurable,?_⟩,rfl⟩
    intro id
    rw [s.identity_irrelevant p fn] at value
    exact (s.expects_iff _).mp ((s.identity_irrelevant p id).trans value)
  · rintro ⟨name,size,⟨writer,enumerable,configurable,value⟩,rfl⟩
    exact ⟨name,size,writer,enumerable,configurable,(s.expects_iff _).mpr (value fn),rfl⟩

def expand (call : Calls S) (table : Table) : Flow.Expansion (Heap S) Invocation Unit :=
  fun req =>
    match Properties.lookup table req.statement with
    | none => .blocked "missing or ambiguous property site"
    | some site =>
      seq (expect req.statement site req.fn)
        (probe call req.holder req.statement.key (site.original req.fn) site.trial site.writable)

def Issued (call : Calls S) (table : Table) (h : Heap S) (q : Invocation) (t : Heap S) :=
  ∃ p, Properties.lookup table q.statement = some p ∧ p.entry.decodes = true ∧
    p.entry.length ≤ 2^53 ∧ Matches q.statement p ∧
    Probed call h q.holder q.statement.key (p.original q.fn) p.trial p.writable t

theorem expand_iff :
    Runs sys (expand call table q) h () t ↔ Issued call table h q t := by
  rw [expand]
  cases site : Properties.lookup table q.statement with
  | none =>
    constructor
    · intro bad
      cases bad
    · rintro ⟨_,hit,_⟩
      rw [site] at hit
      cases hit
  | some p =>
    rw [seq_iff]
    constructor
    · rintro ⟨_,first,last⟩
      obtain ⟨name,size,matchSite,rfl⟩ := expect_iff.mp first
      exact ⟨p,site,name,size,matchSite,probe_iff.mp last⟩
    · rintro ⟨_,hit,name,size,matchSite,steps⟩
      cases Option.some.inj (site.symm.trans hit)
      exact ⟨_,expect_iff.mpr ⟨name,size,matchSite,rfl⟩,probe_iff.mpr steps⟩

theorem send_iff :
    Runs (Flow.plain (expand call table)) (.send q) h () t ↔ Issued call table h q t := by
  rw [Runs.send_iff]
  exact ⟨fun result => expand_iff.mp result.2,fun result => ⟨trivial,expand_iff.mpr result⟩⟩

theorem Issued.frame (run : Issued call table h q t) :
    ∃ o, h.node q.holder = some o ∧ (o.own q.statement.key).isSome = true ∧
      t = h.setNode q.holder (o.erase q.statement.key) := by
  obtain ⟨_,_,_,_,_,steps⟩ := run
  obtain ⟨obj,node,own,after⟩ := final_heap steps
  exact ⟨obj,node,by rw [own]; rfl,after⟩

theorem Issued.unique {other : Calls S} (first : Issued call table h q t)
    (second : Issued other table h q u) : t = u := by
  obtain ⟨_,node,_,done⟩ := first.frame
  obtain ⟨_,found,_,last⟩ := second.frame
  cases Option.some.inj (node.symm.trans found)
  exact done.trans last.symm

end JsProof.Test262.PropertyComposition

#print axioms JsProof.Test262.PropertyComposition.expect_step
#print axioms JsProof.Test262.PropertyComposition.expect_iff
#print axioms JsProof.Test262.PropertyComposition.expand_iff
#print axioms JsProof.Test262.PropertyComposition.send_iff
#print axioms JsProof.Test262.PropertyComposition.Issued.frame
#print axioms JsProof.Test262.PropertyComposition.Issued.unique
