import Test262AnnexPropertyRun

/-!
Compare all four ordinary global snapshots, including the missing binding after a configurable deletion. The frames and expected values are consequences of the composed steps. The primary result does not use the Script's displayed completion value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexProperty
open AnnexEval (V State Form Literal)
open AnnexOverwrite (Flags realm globalId)
open GeneratorMeta (key str repack unpack)
open AnnexEval (enter)

def fn : V := .object (globalId + 2)

/-- Mark the observable gaps deliberately. A new f is missing between
the destructive initial check and declaration execution. A hidden f is
missing only after the final check. -/
def middle : Initial → Option Objects.Descriptor
  | .fresh => none
  | .fixed => some (Initial.fixed.flags.data (str "x"))
  | .hidden => some (Initial.hidden.flags.data (str "x"))

def finalSlot : Initial → Option Objects.Descriptor
  | .fresh => some (Initial.fresh.flags.data fn)
  | .fixed => some (Initial.fixed.flags.data fn)
  | .hidden => none

theorem middle_eq (k : Initial) : afterProbe k.flags k.prior k.value = middle k := by
  cases k <;> rfl

theorem Finished.result {r s t} (ok : Finished fn s r t)
    (g : bound s) (new : s.globals.own (key "f") = some (r.initial.flags.data fn))
    (got : AnnexEval.get s .global .f = some fn)
    (kind : AnnexEval.evaluate s fn .functionType = some (str "function")) :
    bound t ∧ t.globals.own (key "f") = finalSlot r.initial ∧
      r.last.map Literal.value = (if r.initial.prior then some (str "function") else none) := by
  cases ok with
  | endEval existing no =>
    refine ⟨g,?_,by rw [no,existing]; rfl⟩
    cases mode : r.initial <;> rw [mode] at new existing
    · exact new
    · cases existing
    · cases existing
  | checked existing had read tag check =>
    have same := Option.some.inj (read.symm.trans got)
    cases same
    have tt := Option.some.inj (tag.symm.trans kind)
    obtain ⟨other,now,_⟩ := check.after
    refine ⟨other,?_,?_⟩
    · cases mode : r.initial <;> rw [mode] at now existing
      · cases existing
      · exact now
      · exact now
    · rw [had,existing,Option.map_some,tt]
      rfl

structure Snapshots (k : Initial) (s t u out : State) : Prop where
  before : s.globals.own (key "f") = some (k.flags.data k.value)
  between : t.globals.own (key "f") = middle k
  copied : u.globals.own (key "f") = some (k.flags.data fn)
  callable : AnnexEval.invoke u fn = some .undef
  after : out.globals.own (key "f") = finalSlot k
  reference : bound s ∧ bound t ∧ bound u ∧ bound out

theorem Steps.result {p s t u out} (ok : Steps p s t u out) :
    Snapshots p.input.initial s t u out ∧
    p.body.expected.value = p.input.initial.value ∧
    p.input.last.map Literal.value =
      (if p.input.initial.prior then some (str "function") else none) := by
  obtain ⟨g,b,t0,_⟩ := ok.verified.after
  have i := identity (t0.trans ok.ready.freshHeap)
  obtain ⟨g',slot,read,call⟩ := ok.activated.lookup
  have ty := ok.activated.visible
  have terminal := ok.terminal
  rw [i] at slot read call ty terminal
  obtain ⟨last,d,e⟩ := terminal.result g' slot read ty
  have firstValue : AnnexEval.get s .global .f = some p.input.initial.value :=
    repack ok.ready.before rfl
  exact ⟨⟨ok.ready.before,b.trans (middle_eq _),slot,call,d,ok.ready.reference,g,g',last⟩,
    Option.some.inj (ok.checked.symm.trans firstValue),e⟩

theorem fresh_recreated {s t u out} (q : Snapshots .fresh s t u out) :
    s.globals.own (key "f") = some (.fresh .undef) ∧
    t.globals.own (key "f") = none ∧
    u.globals.own (key "f") = some (.fresh fn) ∧
    out.globals.own (key "f") = some (.fresh fn) :=
  ⟨q.before,q.between,q.copied,q.after⟩

theorem hidden_removed {s t u out} (q : Snapshots .hidden s t u out) :
    t.globals.own (key "f") = some (.data (str "x") true false true) ∧
    u.globals.own (key "f") = some (.data fn true false true) ∧
    out.globals.own (key "f") = none :=
  ⟨q.between,q.copied,q.after⟩

theorem fixed_persists {s t u out} (q : Snapshots .fixed s t u out) :
    t.globals.own (key "f") = some (.data (str "x") true true false) ∧
    out.globals.own (key "f") = some (.data fn true true false) :=
  ⟨q.between,q.after⟩

theorem deterministic {p s t u out a b c d}
    (x : Steps p s t u out) (y : Steps p a b c d) :
    s = a ∧ t = b ∧ u = c ∧ out = d := by
  cases Option.some.inj ((prepare_iff.mpr x.ready).symm.trans (prepare_iff.mpr y.ready))
  cases Option.some.inj ((probe_iff.mpr x.verified).symm.trans (probe_iff.mpr y.verified))
  cases Option.some.inj ((publish_iff.mpr x.activated).symm.trans (publish_iff.mpr y.activated))
  cases Option.some.inj ((finish_iff.mpr x.terminal).symm.trans (finish_iff.mpr y.terminal))
  exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.AnnexProperty
