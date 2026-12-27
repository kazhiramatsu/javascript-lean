import Test262ProtoRealmRead
import Test262ProtoRealmRun

/-!
Complete Scripts with a single fresh foreign realm. Every construction
is followed by its own attributed prototype-identity assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProtoRealm
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
theorem Step.count {s c es t} (ok : Step s c (es,t)) :
    es.length = if c.compares then 1 else 0 := by
  cases ok <;> rfl

theorem Ran.count {s cs es t} (ok : Ran s cs (es,t)) :
    es.length = (cs.filter Command.compares).length := by
  suffices ∀ {out}, Ran s cs out → out.1.length = (cs.filter Command.compares).length from
    this ok
  clear ok
  intro out run
  induction run with
  | done => rfl
  | @more _ c es _ cs tail _ head _ ih =>
    change (es ++ tail).length = _
    change tail.length = _ at ih
    rw [List.length_append,head.count,ih,List.filter_cons]
    cases c.compares with
    | false => exact Nat.zero_add _
    | true => exact Nat.add_comm 1 _


def Command.creates : Command → Bool
  | .realm .. => true
  | _ => false

def Program.run (p : Program) : Option Action := execute {} p.commands

def Program.scope (p : Program) : Bool :=
  (p.commands.filter Command.creates).length == 1 && p.commands.any Command.compares

def Program.check (p : Program) : Bool := p.scope && p.run.isSome

def Program.Success (p : Program) : Prop :=
  (p.commands.filter Command.creates).length = 1 ∧
  p.commands.any Command.compares = true ∧
  ∃ es t, Ran {} p.commands (es,t) ∧ es.length = (p.commands.filter Command.compares).length

theorem check_iff {p : Program} : p.check = true ↔ p.Success := by
  rw [Program.check,Program.scope,Bool.and_eq_true,Bool.and_eq_true]
  constructor
  · intro ok
    cases hit : p.run with
    | none => rw [hit] at ok; cases ok.2
    | some out =>
      obtain ⟨es,t⟩ := out
      have ran := execute_iff.mp hit
      exact ⟨Nat.eq_of_beq_eq_true ok.1.1,ok.1.2,es,t,ran,ran.count⟩
  · rintro ⟨count,seen,es,t,ran,_⟩
    exact ⟨⟨by rw [count]; rfl,seen⟩,by rw [Program.run,execute_iff.mpr ran]; rfl⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,read,check_iff.mp ok⟩
end JsProof.Test262.ProtoRealm
