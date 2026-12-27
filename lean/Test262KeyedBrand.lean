import Test262KeyedBrandScope

/-!
A successful assertion must be caused by a missing slot on the actual
receiver. A valid receiver with an invalid key or a missing callback
cannot pass this profile. Optional positive controls first exercise the
empty size getter on a verified, newly constructed instance.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedBrand
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed (Method Slots slot enter)
open GeneratorMeta (Reader)

def run (e : Env) : Command → Option Env
  | .declare d => some (e.declare d)
  | .descriptor k => do
    guard (Method.size.supported k)
    return {e with getter := some k}
  | .control x => do
    let k ← resolve e .getter
    let actual ← e.lookup x
    guard (decide (actual = k))
    return e
  | .rejected c => do
    validate e c
    return e

def Step (e t : Env) : Command → Prop
  | .declare d => t = e.declare d
  | .descriptor k => Method.size.supported k = true ∧ t = {e with getter := some k}
  | .control x => ∃ k, Resolved e .getter k ∧ e.lookup x = some k ∧ Works k ∧ t = e
  | .rejected c => Rejected e c ∧ t = e

def execute (e : Env) : List Command → Option Env
  | [] => some e
  | x::xs => do execute (← run e x) xs

inductive Steps : Env → List Command → Env → Prop where
  | nil : Steps e [] e
  | next : Step e t x → Steps t xs z → Steps e (x::xs) z

def Program.both (p : Program) := (execute {} p.body).isSome
def Passed (p : Program) := ∃ e, Steps {} p.body e

variable {e t : Env} {x : Command} {xs : List Command} {p : Program}

theorem run_iff : run e x = some t ↔ Step e t x := by
  cases x with
  | declare d => exact ⟨fun ok => (Option.some.inj ok).symm,fun ok => congrArg some (Eq.symm ok)⟩
  | descriptor k =>
    constructor
    · intro ok
      obtain ⟨_,available,done⟩ := unpack ok
      cases done;exact ⟨guarded available,rfl⟩
    · rintro ⟨avail,rfl⟩
      exact repack (x := ()) (by rw [avail];rfl) rfl
  | control x =>
    constructor
    · intro ok
      obtain ⟨_,source,ok⟩ := unpack ok
      obtain ⟨_,found,ok⟩ := unpack ok
      obtain ⟨_,same,done⟩ := unpack ok
      cases done
      rw [of_decide_eq_true (guarded same)] at found
      exact ⟨_,resolve_iff.mp source,found,works _,rfl⟩
    · rintro ⟨_,source,found,_,rfl⟩
      exact repack (resolve_iff.mpr source) (repack found
        (repack (x := ()) (by rw [decide_eq_true rfl];rfl) rfl))
  | rejected c =>
    constructor
    · intro ok
      obtain ⟨⟨⟩,ran,done⟩ := unpack ok
      cases done;exact ⟨validate_iff.mp ran,rfl⟩
    · rintro ⟨ran,rfl⟩
      exact repack (validate_iff.mpr ran) rfl

theorem execute_iff : execute e xs = some t ↔ Steps e xs t := by
  constructor
  · intro ok
    induction xs generalizing e with
    | nil => cases ok;exact .nil
    | cons _ _ ih =>
      obtain ⟨_,first,ok⟩ := unpack ok
      exact .next (run_iff.mp first) (ih ok)
  · intro ok
    induction ok with
    | nil => rfl
    | next first _ rest => exact repack (run_iff.mpr first) rest

theorem check_iff : p.both = true ↔ Passed p := by
  rw [Program.both]
  constructor
  · intro ok
    cases hit : execute {} p.body with
    | none => rw [hit] at ok;cases ok
    | some z => exact ⟨z,execute_iff.mp hit⟩
  · rintro ⟨_,ran⟩
    rw [execute_iff.mpr ran];rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,check_iff.mp checked⟩
end JsProof.Test262.KeyedBrand
