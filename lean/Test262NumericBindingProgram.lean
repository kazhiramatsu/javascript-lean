import Test262NumericBindingHeap

/-!
Ancillary helper verification reads the function binding, writes and restores the value, deletes the configurable binding and checks the non-writable name and length on the saved function object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericBinding
open JsProof.Values JsProof.Objects
open GeneratorMeta (World Store hidden fn key poisonCall unpack repack)

inductive Form where
  | prototype | own | loop | newCall | tryNew
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Program where
  | simple (k : Native) (form : Form)
  | descriptor (k : Native) (title : Text) (size : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.helper : Program → Bool
  | .simple .. => false
  | .descriptor .. => true

def Program.kind : Program → Native
  | .simple k _ | .descriptor k .. => k

def probe (k : Native) (title : Text) (size : Nat) : Option Store := do
  let t ← BufferSurface.data (initial k).heap 2 (key k.name) (.object 3) true true
  BufferSurface.names t 3 title size true

def Evidence (k : Native) (title : Text) (size : Nat) (t : Store) :=
  ∃ b, BufferSurface.Probed (initial k).heap 2 (key k.name) (.object 3) true true b ∧
    BufferSurface.Names b 3 title size true t

theorem probe_iff : probe k title n = some t ↔ Evidence k title n t := by
  constructor
  · intro ok
    obtain ⟨b,x,y⟩ := unpack ok
    exact ⟨b,BufferSurface.data_iff.mp x,BufferSurface.names_iff.mp y⟩
  · rintro ⟨b,x,y⟩
    exact repack (BufferSurface.data_iff.mpr x) (BufferSurface.names_iff.mpr y)

def Checks : Program → Prop
  | .simple k .loop => ∀ act,
    ForIn.Walk (ForIn.guarded k.text act) (initial k).heap (ForIn.start 2) [] (initial k).heap
  | .simple _ _ => True
  | .descriptor k s n => ∃ t, Evidence k s n t

def valid : Program → Bool
  | .simple .. => true
  | .descriptor k s n => (probe k s n).isSome

theorem checked : valid p = true ↔ Checks p := by
  cases p with
  | simple k form =>
    cases form <;> try exact ⟨fun _ => trivial,fun _ => rfl⟩
    exact ⟨fun _ => stable k,fun _ => rfl⟩
  | descriptor k s n =>
    rw [valid,Checks]
    constructor
    · cases result : probe k s n with
      | none => intro h;cases h
      | some t => exact fun _ => ⟨t,probe_iff.mp result⟩
    · rintro ⟨t,ok⟩;rw [probe_iff.mpr ok];rfl

def approved (helper : Bool) (p : Program) := decide (p.helper = helper) && valid p

structure Runs (helper : Bool) (p : Program) : Prop where
  helperChoice : p.helper = helper
  signature : Signature p.kind
  checks : Checks p

theorem approved_iff : approved helper p = true ↔ Runs helper p := by
  rw [approved,Bool.and_eq_true,decide_eq_true_eq,checked]
  exact ⟨fun ok => ⟨ok.1,signature p.kind,ok.2⟩,fun ok => ⟨ok.helperChoice,ok.checks⟩⟩

theorem Runs.deletes (ok : Runs true (.descriptor k s n)) :
    ∃ b t, BufferSurface.Probed (initial k).heap 2 (key k.name) (.object 3) true true b ∧
      (∃ o, b.node 2 = some o ∧ o.own (key k.name) = none) ∧ BufferSurface.Names b 3 s n true t := by
  obtain ⟨t,b,start,other⟩ := ok.checks
  exact ⟨_,_,start,start.deleted,other⟩

end JsProof.Test262.NumericBinding
