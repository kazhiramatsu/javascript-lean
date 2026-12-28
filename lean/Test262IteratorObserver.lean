import Test262IteratorObserverRun

/-!
The same checked script covers the ordinary observer, the extra
call observer and the negative receiver checks. A successful verdict
contains the exact sequence of acquisitions and calls or a proof of
slot rejection with an unchanged heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorObserver
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take text datum)
open IteratorPlan (staticRead iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root stuck)
open Iteration.From (Handle)
open Assignment.Closing (Hooks returnKey)
open IteratorStream (completed complete_ok)
open IteratorShape (fromId)
open IteratorFrom (ObjectResult initial cfg returnFn func)

def Program.run (p : Program) : Option Memory :=
  match p.check with
  | .valid a b same => do
    let (c,h) ← create initial p.setup false
    observe c h a b same
  | .invalid xs => invalidRun p.setup xs

def Program.both (p : Program) := p.run.isSome

def Passed (p : Program) (z : Memory) : Prop :=
  match p.check with
  | .valid a b same =>
    ∃ c h, create initial p.setup false = some (c,h) ∧ observe c h a b same = some z ∧
    ∃ w t v m got,
      Iteration.Observed.Acquired (proxy c) (ops c) cfg h c.proxy w t ∧ Matches c t a ∧
      w.slot = some ⟨c.proxy,m⟩ ∧
      Proxies.get (proxy c) (ops c).call t c.proxy returnKey (.object c.proxy) = some got ∧
      Iteration.From.afterReturn (ops c) root c.proxy got = (.normal v,z) ∧
      Equal c same v ∧ Matches c z b
  | .invalid xs =>
    invalidRun p.setup xs = some z ∧
    ∃ w h c, borrow = some (w,h) ∧ create (h.allocate {prototype := some root}).2 p.setup true = some (c,z) ∧
      c.proxy ≠ w.owner.id ∧ Matches c z xs ∧
      Iteration.Observed.leave (proxy c) (ops c) root z (IteratorFrom.slot w.owner (.object c.proxy)) =
        some (.typeError,z)

variable {p : Program} {z h : Memory}

theorem run_iff : p.run = some z ↔ Passed p z := by
  unfold Program.run Passed
  cases p.check with
  | valid a b same =>
    constructor
    · intro ok
      obtain ⟨⟨c,t⟩,made,done⟩ := unpack ok
      exact ⟨_,_,made,done,observed done⟩
    · rintro ⟨_,_,made,done,_⟩
      exact repack made done
  | invalid xs => exact ⟨fun ok => ⟨ok,invalid_untouched ok⟩,And.left⟩

theorem check_iff : p.both = true ↔ ∃ z, Passed p z := by
  rw [Program.both]
  constructor
  · intro ok
    cases hit : p.run with
    | none => rw [hit] at ok;cases ok
    | some z => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨_,done⟩
    rw [run_iff.mpr done];rfl

theorem Passed.unique (a : Passed p h) (b : Passed p z) : h = z :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p z, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p z

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  obtain ⟨z,ran⟩ := check_iff.mp checked
  exact ⟨ts,p,z,lexedWith lexAll bind comment lex mode,read,ran⟩
end JsProof.Test262.IteratorObserver
