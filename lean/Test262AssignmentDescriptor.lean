import Test262AssignmentDescriptorLoop

/-!
Two independent materializations around one write. If present, the
final assertion uses ordinary Get on the heap after both loops.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentDescriptor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open CompoundAccess (constant require_eq)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Hooks)

def observe (h : World) (target : ObjectId) : Option V → Bool
  | none => true
  | some expected =>
    match Objects.get (call target) h target reduceKey (.object target) h.nodes.length with
    | some (.normal v,_) => decide (v = expected)
    | _ => false

def Observed (h : World) (target : ObjectId) : Option V → Prop
  | none => True
  | some expected => ∃ t, Get (call target) h target reduceKey (.object target)
      h.nodes.length (.normal expected,t)

theorem observe_iff {target : ObjectId} {h : World} {expected : Option V} :
    observe h target expected = true ↔ Observed h target expected := by
  cases expected with
  | none => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | some wanted =>
    rw [observe,Observed]
    constructor
    · intro ok
      split at ok
      · rename_i v u eq
        cases of_decide_eq_true ok
        exact ⟨u,get_iff.mpr eq⟩
      · cases ok
    · rintro ⟨_,proof⟩
      rw [get_iff.mp proof]
      exact decide_eq_true rfl

def Program.run (strict : Bool) (p : Program) : Option World := do
  let (id,h) ← p.setup.create
  let (old,t) ← snapshot h id
  let (_,u) ← step id strict p.rhs t
  let (new,w) ← snapshot u id
  let z ← loop w old new p.different
  guard (observe z id p.observed)
  return z

def Program.check (strict : Bool) (p : Program) := (p.run strict).isSome
def Program.both (p : Program) := p.check false && p.check true

def Passed (strict : Bool) (p : Program) (z : World) : Prop :=
  ∃ id h old t v u new w, p.setup.create = some (id,h) ∧ Snapshot h id old t ∧
    Executed id strict p.rhs t v u ∧ Snapshot u id new w ∧
    Iterated w old new p.different z ∧ Observed z id p.observed

variable {strict : Bool} {p : Program} {h : World}

theorem run_iff : p.run strict = some h ↔ Passed strict p h := by
  unfold Program.run
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,setup,rest⟩ := unpack ok
    obtain ⟨⟨_,_⟩,first,rest⟩ := unpack rest
    obtain ⟨⟨_,_⟩,run,rest⟩ := unpack rest
    obtain ⟨⟨_,_⟩,second,rest⟩ := unpack rest
    obtain ⟨_,both,rest⟩ := unpack rest
    obtain ⟨_,check,done⟩ := unpack rest
    cases done
    exact ⟨_,_,_,_,_,_,_,_,setup,snapshot_iff.mp first,step_iff.mp run,snapshot_iff.mp second,
      loop_iff.mp both,observe_iff.mp (guarded check)⟩
  · rintro ⟨_,_,_,_,_,_,_,_,setup,first,run,second,both,check⟩
    refine repack setup (repack (snapshot_iff.mpr first) (repack (step_iff.mpr run)
      (repack (snapshot_iff.mpr second) (repack (loop_iff.mpr both) ?_))))
    rw [observe_iff.mpr check]
    rfl

theorem check_iff : p.check strict = true ↔ ∃ last, Passed strict p last := by
  rw [Program.check]
  constructor
  · intro ok
    cases hit : p.run strict with
    | none => rw [hit] at ok; cases ok
    | some last => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨last,proof⟩
    rw [run_iff.mpr proof]; rfl

theorem Passed.unique {u : World} (a : Passed strict p h) (b : Passed strict p u) :
    h = u := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed strict p h

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check strict = true) : Pass strict (script strict src) := by
  obtain ⟨h,ok⟩ := check_iff.mp checked
  exact ⟨ts,p,h,lexedWith lexAll bind comment lex strict,read,ok⟩

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  rw [Program.both,Bool.and_eq_true] at checked
  cases mode with
  | false => exact pass bind comment lex read checked.1
  | true => exact pass bind comment lex read checked.2
end JsProof.Test262.AssignmentDescriptor
