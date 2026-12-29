import Test262AnnexGlobalProbe

/-!
A fresh global declaration belongs to the outer Script. A pre-existing property is defined before all three host Script calls. Its Annex B var pass happens only on entry to the second Script. The helper's first invocation restores the original descriptor before that point.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexGlobal
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Literal Block Form Reader enter get invoke)
open AnnexProperty (Initial self view expectation afterProbe allowed permit)
open AnnexOverwrite (Flags realm globalId)

structure Program where
  initial : Initial
  block : Block
  expected : Literal
  last : Option Literal
  deriving Lean.ToExpr

def bindGlobal (s : State) : Option State := do
  let a ← LexicalDynamic.declare s.globals (key "global") false
  let b ← LexicalDynamic.put a (key "global") self
  pure {s with globals := b}

def aliases (form : Form) (s : State) :=
  AnnexEval.bindings .absent .global false form.declarations s

def setup (k : Initial) (form : Form) : Option State := do
  if k.prior then
    let s ← bindGlobal realm
    AnnexOverwrite.define s (flags k) k.value
  else
    bindGlobal (← aliases form realm)

def activate (k : Initial) (form : Form) (s : State) :=
  if k.prior then aliases form s else some s

def alternate (form : Form) : Option Objects.Descriptor :=
  if AnnexEval.Name.alternate ∈ form.declarations then some (.data .undef true true false) else none

def Aliased (s t : State) :=
  ∃ a b, LexicalDynamic.declare s.globals (key "global") false = some a ∧
    LexicalDynamic.put a (key "global") self = some b ∧ t = {s with globals := b}

theorem aliased_iff : bindGlobal s = some t ↔ Aliased s t := by
  constructor
  · intro ok
    obtain ⟨_,first,ok⟩ := unpack ok
    obtain ⟨_,write,eq⟩ := unpack ok
    exact ⟨_,_,first,write,(Option.some.inj eq).symm⟩
  · rintro ⟨_,_,first,write,rfl⟩
    exact repack first (repack write rfl)

abbrev Created (form : Form) (s u : State) :=
  AnnexEval.Aliases .absent .global false form.declarations s u

inductive Ordered (k : Initial) (form : Form) (s u : State) : Prop
  | nested : k.prior = true → Aliased realm pre →
      Objects.Properties.Applied pre.globals (key "f") (.full ((flags k).data k.value)) s.globals →
      Created form s u → Ordered k form s u
  | direct : k.prior = false → Created form realm pre → Aliased pre s → u = s → Ordered k form s u

structure Prepared (k : Initial) (form : Form) (s u : State) : Prop where
  order : Ordered k form s u
  ready : clean s
  aliasKept : clean u
  original : s.globals.own (key "f") = some ((flags k).data k.value)
  retained : u.globals.own (key "f") = some ((flags k).data k.value)
  before : s.globals.own (key "_f") = (if k.prior then none else alternate form)
  after : u.globals.own (key "_f") = alternate form
  fresh : u.functions = realm.functions

theorem ordered (made : setup k form = some s) (started : activate k form s = some u) :
    Ordered k form s u := by
  rw [setup] at made
  rw [activate] at started
  split at made
  next yes =>
    obtain ⟨_,aliasReady,defined⟩ := unpack made
    rw [ite_eq_left yes] at started
    exact .nested yes (aliased_iff.mp aliasReady) (AnnexOverwrite.defined defined).1
      (AnnexEval.bindings_iff.mp started)
  next no =>
    obtain ⟨_,legacy,aliasReady⟩ := unpack made
    rw [ite_eq_right no] at started
    exact .direct (Bool.eq_false_iff.mpr no) (AnnexEval.bindings_iff.mp legacy)
      (aliased_iff.mp aliasReady) (Option.some.inj started).symm

theorem prepare (k : Initial) (form : Form) :
    ∃ s u, setup k form = some s ∧ activate k form s = some u ∧
    Prepared k form s u := by
  suffices facts : ∃ s u, setup k form = some s ∧ activate k form s = some u ∧
      clean s ∧ clean u ∧
      s.globals.own (key "f") = some ((flags k).data k.value) ∧
      u.globals.own (key "f") = some ((flags k).data k.value) ∧
      s.globals.own (key "_f") = (if k.prior then none else alternate form) ∧
      u.globals.own (key "_f") = alternate form ∧ u.functions = realm.functions by
    obtain ⟨s,u,a,b,c,d,e,f,g,h,i⟩ := facts
    exact ⟨s,u,a,b,ordered a b,c,d,e,f,g,h,i⟩
  cases k <;> cases form <;> exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem prepared (made : setup k form = some s) (started : activate k form s = some u) :
    Prepared k form s u := by
  obtain ⟨_,_,a,b,p⟩ := prepare k form
  cases a.symm.trans made
  cases b.symm.trans started
  exact p

end JsProof.Test262.AnnexGlobal
