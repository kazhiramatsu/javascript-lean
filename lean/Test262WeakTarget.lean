import Test262WeakTargetObserve

/-!
A complete reflective Script, including preceding and later public
observations. Every successful allocation is checked for all synchronous
collection choices.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WeakTarget
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World functionObject)
open WeakLife (Brand Operand proto eval)
open Weak (Action Frame)
open KeyedTable (verifyRead)
def frames (s : State) : List Command → Option (List Frame × State)
  | [] => some ([],s)
  | c::cs => do
    let (f,t) ← plan s c
    let (fs,z) ← frames t cs
    return (f::fs,z)

inductive Plans : State → List Command → List Frame → State → Prop
  | done : Plans s [] [] s
  | more : Planned s c f t → Plans t cs fs z → Plans s (c::cs) (f::fs) z

variable {s z : State} {c : Command} {cs : List Command} {f : Frame} {fs : List Frame}

theorem compiled (ok : frames s cs = some (fs,z)) : Plans s cs fs z := by
  induction cs generalizing s fs with
  | nil => cases ok;exact .done
  | cons _ _ ih =>
    obtain ⟨⟨_,_⟩,one,more⟩ := unpack ok
    obtain ⟨⟨_,_⟩,tail,done⟩ := unpack more
    cases done
    exact .more (planned one) (ih tail)

def Program.both (p : Program) : Bool :=
  (setup p).any fun s => (frames s p.body).any fun out => Weak.check {} out.1

def Passed (p : Program) :=
  ∃ s fs z, setup p = some s ∧ Plans s p.body fs z ∧ Weak.Guaranteed fs

theorem check {p : Program} (ok : p.both = true) : Passed p := by
  unfold Program.both at ok
  cases init : setup p with
  | none => rw [init] at ok;cases ok
  | some s =>
    rw [init] at ok
    change (frames s p.body).any _ = true at ok
    cases ran : frames s p.body with
    | none => rw [ran] at ok;cases ok
    | some pair =>
      cases pair with
      | mk fs z =>
        rw [ran] at ok
        exact ⟨s,fs,z,init,compiled ran,Weak.guaranteed_iff.mp ok⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,check checked⟩
end JsProof.Test262.WeakTarget
