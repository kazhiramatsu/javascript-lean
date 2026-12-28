import Test262AnnexOverwrite
import Test262DescriptorVerify
import ObjectRules

/-!
A pinned verifyProperty on a projected ordinary global. The helper reads, enumerates, trial-writes, restores the value, tries deletion and optionally defines the saved descriptor. The embedding checks the frame of the real object heap and the surviving global self-reference.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexProperty
open AnnexEval (V State Form Literal)
open AnnexOverwrite (Flags realm globalId)
open GeneratorMeta (key str repack unpack)

/-- Location and flags of the explicit var global = fnGlobalObject() alias.
Fresh var bindings made by sloppy eval are configurable. -/
def self : V := .object globalId
def alias : Objects.Descriptor := .data self true true true
abbrev bound (s : State) := s.globals.own (key "global") = some alias

def view (s : State) : DescriptorScripts.Store :=
  (⟨s.functions.heap.nodes,{}⟩ : DescriptorScripts.Store).setNode globalId s.globals

theorem allowed {P : Prop} [Decidable P] {u : Unit} (h : guard P = some u) : P := by
  by_cases ok : P
  · exact ok
  · simp only [guard,ok] at h
    cases h

theorem permit {P : Prop} [Decidable P] (ok : P) : (guard P : Option Unit) = some () := by
  simp only [guard,ok]
  rfl

/-- A successful projection checks that the helper did not change any
other object, that the alias survived, and that the global's f descriptor
is exactly what is expected after the probe or write. -/
def project (s : State) (h : DescriptorScripts.Store) (d : Option Objects.Descriptor) :
    Option State := do
  let g ← h.node globalId
  guard (h.extra.invalid = false)
  guard (g.own (key "global") = some alias)
  guard (g.own (key "f") = d)
  let t := {s with globals := g}
  guard (h.nodes = (view t).nodes)
  pure t

structure Projection (s : State) (h : DescriptorScripts.Store)
    (d : Option Objects.Descriptor) (t : State) : Prop where
  node : h.node globalId = some t.globals
  valid : h.extra.invalid = false
  global : bound t
  slot : t.globals.own (key "f") = d
  nodes : h.nodes = (view t).nodes
  frame : t = {s with globals := t.globals}

theorem project_iff {s h d t} : project s h d = some t ↔ Projection s h d t := by
  constructor
  · intro ok
    obtain ⟨_,node,ok⟩ := unpack ok
    obtain ⟨_,a,ok⟩ := unpack ok
    obtain ⟨_,b,ok⟩ := unpack ok
    obtain ⟨_,c,ok⟩ := unpack ok
    obtain ⟨_,e,ok⟩ := unpack ok
    cases ok
    exact ⟨node,allowed a,allowed b,allowed c,allowed e,rfl⟩
  · intro ok
    refine repack ok.node (repack (permit ok.valid) (repack (permit ok.global)
      (repack (permit ok.slot) (repack (permit ?_) ?_))))
    · rw [← ok.frame]
      exact ok.nodes
    · exact congrArg some ok.frame.symm

def expectation (flags : Flags) : Objects.Object :=
  let assign := fun (o : Objects.Object) (name : String) (b : Bool) =>
    o.put (key name) (.fresh (.primitive (.flag b)))
  let a := assign DescriptorScripts.normalObject "enumerable" flags.enumerable
  let b := assign a "writable" true
  assign b "configurable" flags.configurable

def afterProbe (flags : Flags) (undo : Bool) (v : V) :=
  if undo || !flags.configurable then some (flags.data v) else none

def probe (flags : Flags) (undo : Bool) (v : V) (s : State) : Option State := do
  guard (s.globals.own (key "global") = some alias)
  guard (s.globals.own (key "f") = some (flags.data v))
  let h ← DescriptorScripts.verifyPresent (view s) globalId (key "f")
    (flags.data v) (expectation flags) undo
  project s h (afterProbe flags undo v)

structure Probe (flags : Flags) (undo : Bool) (v : V) (s t : State) : Prop where
  global : bound s
  before : s.globals.own (key "f") = some (flags.data v)
  checked : ∃ h, DescriptorScripts.verifyPresent (view s) globalId (key "f")
      (flags.data v) (expectation flags) undo = some h ∧
    Projection s h (afterProbe flags undo v) t

theorem probe_iff {flags undo v s t} : probe flags undo v s = some t ↔ Probe flags undo v s t := by
  constructor
  · intro ok
    obtain ⟨_,a,ok⟩ := unpack ok
    obtain ⟨_,b,ok⟩ := unpack ok
    obtain ⟨_,c,ok⟩ := unpack ok
    exact ⟨allowed a,allowed b,_,c,project_iff.mp ok⟩
  · intro ok
    obtain ⟨_,c,step⟩ := ok.checked
    exact repack (permit ok.global) (repack (permit ok.before) (repack c (project_iff.mpr step)))

theorem Probe.after {flags undo v s t} (ok : Probe flags undo v s t) :
    bound t ∧ t.globals.own (key "f") = afterProbe flags undo v ∧
    t.functions = s.functions ∧ t.returns = s.returns := by
  obtain ⟨_,_,out⟩ := ok.checked
  exact ⟨out.global,out.slot,by rw [out.frame],by rw [out.frame]⟩

end JsProof.Test262.AnnexProperty
