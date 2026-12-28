import Test262SineClosureCall

/-!
The declaration creates a writable non-deletable global slot. The two private function names are absent at Script scope. Quantify over arbitrary supplied approximations and inspect the actual final value descriptor independently of which Number was computed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SineClosure
open Objects (Object ObjectId Heap Descriptor Get)
open GeneratorMeta (V key str num fn hidden ascii unpack repack)
open FunctionReturn (Frame Env enter fetch)
open FunctionNew (base ordinary ordinaryFunction deny)
open Compound.ArithmeticNumber (sum quotient)
open Values (Number Text)

def global (value : V) : Object :=
  {properties := [(key "__val",.data value true true false),hidden "Math" (.object 5) true]}

def visible (g : Object) : Option Text := do
  let .none := g.own (key "sinx") | none
  pure (ascii "undefined")

def write (s : Sample) :=
  LexicalDynamic.put (global .undef) (key "__val") (wrap s.result)

theorem installed (s : Sample) : write s = some (global (wrap s.result)) := rfl

structure Program where
  first : Text
  last : Text
  deriving Lean.ToExpr

structure Result where
  observed : Program
  sample : Sample
  after : Object

def run (impl : Approx) (strict : Bool) : Option Result := do
  let first ← visible (global .undef)
  let s ← calculate impl strict allocate.callback half
  let g ← write s
  let last ← visible g
  pure ⟨⟨first,last⟩,s,g⟩

def hiddenName : Program := ⟨ascii "undefined",ascii "undefined"⟩

theorem completed {impl s} (strict : Bool) (steps : Computes impl half s) :
    run impl strict = some ⟨hiddenName,s,global (wrap s.result)⟩ :=
  repack (rfl : visible (global .undef) = some (ascii "undefined"))
    (repack ((calculate_iff strict true).mpr steps) (repack (installed s) rfl))

theorem scope {impl strict out} (done : run impl strict = some out) :
    Computes impl half out.sample ∧ out.after = global (wrap out.sample.result) ∧
    out.after.own (key "__val") = some (.data (wrap out.sample.result) true true false) ∧
    out.after.own (key "sinx") = none ∧ out.after.own (key "derivative") = none ∧
    out.observed = hiddenName := by
  obtain ⟨s,valid,_⟩ := total impl half
  rw [completed strict valid] at done
  cases done
  exact ⟨valid,rfl,rfl,rfl,rfl,rfl⟩

def Observed (strict : Bool) (p : Program) :=
  ∀ impl : Approx, ∃ out, run impl strict = some out ∧ out.observed = p

def check (p : Program) := decide (p.first = ascii "undefined" ∧ p.last = ascii "undefined")

theorem check_iff {p} (strict : Bool) : check p = true ↔ Observed strict p := by
  constructor
  · intro ok impl
    obtain ⟨s,valid,_⟩ := total impl half
    obtain ⟨first,last⟩ := p
    have eq : first = ascii "undefined" ∧ last = ascii "undefined" :=
      of_decide_eq_true ok
    cases eq.1
    cases eq.2
    exact ⟨_,completed strict valid,rfl⟩
  · intro ok
    obtain ⟨out,ran,rfl⟩ := ok id
    rw [(scope ran).2.2.2.2.2]
    rfl

end JsProof.Test262.SineClosure
