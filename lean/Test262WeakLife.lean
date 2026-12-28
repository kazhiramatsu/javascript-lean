import Test262WeakLifePlan

/-!
The certificate binds the entire input and both Script goals to a
sequence of public observations and slot transitions. All admissible
synchronous collections give the same reply sequence. It does not
assume that collection or a cleanup job ever occurs.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WeakLife
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open KeyedTable (State Leaf value bound verifyRead)
open Weak (Method Frame Action Reply)

def Program.both (p : Program) : Bool :=
  (frames initial p.body).any fun out => Weak.check {} out.1

def Passed (p : Program) :=
  ∃ fs z, Plans initial p.body fs z ∧ Weak.Guaranteed fs

theorem check {p : Program} (ok : p.both = true) : Passed p := by
  unfold Program.both at ok
  cases ran : frames initial p.body with
  | none => rw [ran] at ok;cases ok
  | some pair =>
    cases pair with
    | mk fs z =>
      rw [ran] at ok
      exact ⟨fs,z,compiled ran,Weak.guaranteed_iff.mp ok⟩

theorem stable {p : Program} (ok : p.both = true) :
    ∃ fs z, Plans initial p.body fs z ∧
      Weak.Replay {} fs (Weak.replies {} fs) ∧
      ∀ rs, Weak.Replay {} fs rs → Weak.replies {} fs = rs ∧ Weak.Accepted fs rs := by
  obtain ⟨fs,z,plans,all⟩ := check ok
  exact ⟨fs,z,plans,Weak.replay_exists _ _,fun _ exec =>
    ⟨Weak.replies_stable Weak.linked_initial exec,all _ exec⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,check checked⟩
end JsProof.Test262.WeakLife
