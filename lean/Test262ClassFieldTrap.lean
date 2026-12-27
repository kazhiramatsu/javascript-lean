import Test262ClassFieldTrapObserve

/-!
Source-to-trace claims for public field creation on a proxy or a
receiver frozen by its own initializer. The three modes have different
harness and strictness requirements, carried in the Script claim.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldTrap
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open Objects.ClassDefinition (Pending Start fillVia FilledVia)
open JsProof.Test262.Runtime (Lexeme)
open CompoundAccess (plain)

def log (body : Log) (fs : List Field) (xs : List Access) (vs : List Expected) :
    Option World := do
  let (_,_,r,t) ← start true
  let (.normal (),u) ← fillVia (r.hooks (some body)) init r.receiver t (fs.map Field.pending)
    | none
  let z := put u "t" (.object r.receiver)
  reads r z xs
  compare r z vs

def Observed (body : Log) (fs : List Field) (xs : List Access) (vs : List Expected) (w : World) :=
  ∃ c h r t u z, Started true c h r t ∧
    FilledVia (r.hooks (some body)) init r.receiver t (fs.map Field.pending) u ∧
    Delivered r body t (fs.map Field.pending) u ∧
    run c (some body) fs h = (.normal r,u) ∧
    z = put u "t" (.object r.receiver) ∧ ReadAll r z xs ∧
    compare r z vs = some w ∧ Compared r z vs w

theorem log_checked {body : Log} {fs xs vs w} :
    log body fs xs vs = some w ↔ Observed body fs xs vs w := by
  constructor
  · intro ran
    obtain ⟨⟨_,_,_,_⟩,made,ran⟩ := unpack ran
    obtain ⟨⟨result,_⟩,fields,ran⟩ := unpack ran
    cases result with
    | normal =>
      obtain ⟨_,access,done⟩ := unpack ran
      have born := start_iff.mp made
      have initDone := ClassDefinition.filledVia_iff.mp fields
      exact ⟨_,_,_,_,_,_,born,initDone,delivered born.2.2.1 initDone,born.finished fields,
        rfl,(reads_iff born.2.2.1).mp access,done,compared done⟩
    | _ => cases ran
  · rintro ⟨_,_,_,_,_,_,born,fields,_,_,rfl,access,done,_⟩
    exact repack (start_iff.mpr born) (repack (ClassDefinition.filledVia_iff.mpr fields)
      (repack ((reads_iff born.2.2.1).mpr access) done))

def Program.run : Program → Option World
  | .trap fs => ClassFieldTrap.trap fs
  | .frozen fs => ClassFieldTrap.freeze fs
  | .log body fs xs vs => ClassFieldTrap.log body fs xs vs

def Passed : Program → World → Prop
  | .trap fs,w => Raised fs w
  | .frozen fs,w => Frozen fs w
  | .log body fs xs vs,w => Observed body fs xs vs w

def Program.accept (mode : Mode) (p : Program) :=
  decide (p.mode = mode) && p.run.isSome

variable {p : Program} {mode : Mode} {w : World}

theorem run_iff : p.run = some w ↔ Passed p w := by
  cases p with
  | trap => exact trap_iff
  | frozen => exact freeze_iff
  | log => exact log_checked

theorem accept_iff : p.accept mode = true ↔ p.mode = mode ∧ ∃ w, Passed p w := by
  rw [Program.accept,Bool.and_eq_true]
  constructor
  · rintro ⟨same,ok⟩
    cases ran : p.run with
    | none => rw [ran] at ok; cases ok
    | some _ => exact ⟨of_decide_eq_true same,_,run_iff.mp ran⟩
  · rintro ⟨same,_,ok⟩
    rw [run_iff.mpr ok]
    exact ⟨decide_eq_true same,rfl⟩

def Pass (mode : Mode) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p w, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.mode = mode ∧ Passed p w

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.accept mode = true) (strict : Bool) : Pass mode strict (script strict src) := by
  obtain ⟨same,_,result⟩ := accept_iff.mp checked
  exact ⟨_,_,_,lexedWith lexAll bind comment lex strict,read,same,result⟩
end JsProof.Test262.ClassFieldTrap
