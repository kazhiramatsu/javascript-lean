import Test262LiteralCopyProbe

/-!
For object rest, excluded bindings are read before the rest object is allocated. An object spread may already have own keys, which do not enter the exclusion list. Records agree with the internal-method trace and with every external array comparison. The property helper then tests and deletes each selected data property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralCopy
open Objects
open GeneratorMeta (V key num str flag ascii unpack repack)
open Values (Text)
def initialDest (p : Program) : Object :=
  match p.form with
  | .spreadExisting => ((plain.put one (.fresh (num 0))).put (key "foo") (.fresh (num 0))).put
      (key "0") (.fresh (num 0))
  | .spreadEnumerable =>
    let d := Descriptor.fresh (text p.original)
    ((plain.put two d).put (key "enumerableString") d).put (key "1") d
  | _ => plain

def readExcluded (p : Program) (h : Store) : List Key → Option Store
  | [] => some h
  | k::ks => do
    let (.normal .undef,t) ← (ops p).read h proxy k | none
    readExcluded p t ks

inductive Excluded (p : Program) : Store → List Key → Store → Prop where
  | done : Excluded p h [] h
  | step {h k u ks t} : Proxies.get (hooks p) calls h proxy k (.object proxy) =
      some (.normal .undef,u) → Excluded p u ks t → Excluded p h (k::ks) t

theorem prefix_reads {p h ks t} (ok : readExcluded p h ks = some t) :
    Excluded p h ks t := by
  induction ks generalizing h with
  | nil => cases ok; exact .done
  | cons k ks ih =>
    obtain ⟨⟨r,u⟩,got,done⟩ := unpack ok
    cases r with
    | normal v =>
      cases v with
      | primitive d =>
        cases d with
        | undef => exact .step got (ih done)
        | _ => cases done
      | _ => cases done
    | _ => cases done

theorem no_traps (p : Program) :
    readExcluded p (base p.form) (exclude p.form) = some (base p.form) := by
  cases p with
  | mk kind => cases kind <;> rfl

def start (p : Program) := ((base p.form).allocate (initialDest p)).2

theorem entry (p : Program) :
    Excluded p (base p.form) (exclude p.form) (base p.form) ∧
      (base p.form).node dest = none ∧ (start p).node dest = some (initialDest p) ∧
      (start p).node target = some plain ∧
      (ops p).keys (start p) proxy = some (.normal (listed p.form),snapshot (start p)) := by
  refine ⟨prefix_reads (no_traps p),?_,?_,?_,?_⟩ <;>
    cases p with
    | mk kind => cases kind <;> rfl

structure Result where
  trace : Assign.Trace Memory Unit
  final : Store

def consistent (p : Program) (h : Store) (es : List Assign.Event) : Bool :=
  decide (h.extra.snapshots = 1 ∧ h.extra.own = descriptors es ∧ h.extra.gets = reads es ∧
    h.extra.own = wanted p.form ∧ h.extra.gets = picks p.form)

def run (p : Program) : Option Result := do
  let u ← readExcluded p (base p.form) (exclude p.form)
  let (_,h) := u.allocate (initialDest p)
  let t ← Copy.run (ops p) h dest (.object proxy) (exclude p.form)
  guard (t.result = .normal ())
  guard (consistent p t.heap t.events)
  let after ← verifyAll (text p.actual) t.heap (picks p.form)
  pure ⟨t,after⟩

def Execution (p : Program) (r : Result) : Prop :=
  Excluded p (base p.form) (exclude p.form) (base p.form) ∧
    Copy.Copies (ops p) (start p) dest (.object proxy) (exclude p.form) r.trace ∧
    r.trace.result = .normal () ∧ consistent p r.trace.heap r.trace.events = true ∧
    verifyAll (text p.actual) r.trace.heap (picks p.form) = some r.final

theorem run_iff {p r} : run p = some r ↔ Execution p r := by
  rw [run]
  constructor
  · intro ok
    obtain ⟨u,first,ok⟩ := unpack ok
    rw [no_traps] at first
    cases first
    obtain ⟨t,got,ok⟩ := unpack ok
    obtain ⟨_,normal,ok⟩ := unpack ok
    obtain ⟨_,agree,ok⟩ := unpack ok
    obtain ⟨_,done,ok⟩ := unpack ok
    cases ok
    have eq : t.result = .normal () := by
      by_cases h : t.result = .normal ()
      · exact h
      · rw [guard,ite_eq_right h] at normal; cases normal
    exact ⟨(entry p).1,Copy.copies_iff.mp got,eq,GeneratorMeta.guarded agree,done⟩
  · rcases r with ⟨t,after⟩
    rintro ⟨_,copied,normal,agree,done⟩
    refine repack (no_traps p) ?_
    exact repack (Copy.copies_iff.mpr copied)
      (repack (show guard (t.result = .normal ()) = some () by rw [guard,ite_eq_left normal]; rfl)
        (repack (show guard (consistent p t.heap t.events = true) = some () by
          change consistent p t.heap t.events = true at agree
          rw [agree]; rfl) (repack done rfl)))

theorem observed {p r} (ok : Execution p r) :
    r.final.extra.snapshots = 1 ∧ r.final.extra.own = Copy.retaining (exclude p.form) (listed p.form) ∧
      (∀ k, k ∈ r.final.extra.own ↔ k ∈ listed p.form ∧ k ∉ exclude p.form) ∧
      r.final.extra.gets = shown r.trace.events ∧ r.final.extra.gets = writes r.trace.events ∧
      r.final.extra.own = wanted p.form ∧ r.final.extra.gets = picks p.form ∧
      Checks (text p.actual) r.trace.heap (picks p.form) r.final := by
  rcases r with ⟨⟨result,t,es⟩,after⟩
  obtain ⟨_,copied,normal,agree,done⟩ := ok
  change result = .normal () at normal
  subst result
  obtain ⟨xs,u,listedOk,descs,filteredKeys,visible,written⟩ := filtered copied
  rw [(entry p).2.2.2.2] at listedOk
  cases listedOk
  obtain ⟨checked,extra⟩ := checked_all done
  obtain ⟨one,keys,gets,a,b⟩ := of_decide_eq_true agree
  rw [extra]
  exact ⟨one,keys.trans descs,by rw [keys]; exact filteredKeys,
    gets.trans visible,gets.trans written.symm,a,b,checked⟩

end JsProof.Test262.LiteralCopy
