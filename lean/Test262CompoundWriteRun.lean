import Test262CompoundWriteSetup

/-!
A successful short circuit and a strict failure to write are the
only branches modeled here. Demanded operator or getter exceptions
are excluded from the proof of a failed Set.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundWrite
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open Objects.Compound (Operator)
open Objects.Compound.Property (Hooks Expression)

def constant (v : V) : Expression State := fun h => some (.normal v,h)
def Program.name (p : Program) := GeneratorMeta.ascii p.property
def Program.key (p : Program) : Key := .string p.name
def Program.actions (p : Program) :=
  Objects.Compound.Property.actions hooks true (constant obj)
    (constant (.primitive (.text p.name))) (constant p.rhs) (fun h op => Compound.calculate op h)

def Program.read (p : Program) (h : World) : Option (Outcome State V) :=
  get call h target p.key obj h.nodes.length

def compute (h : World) (old rhs : V) : Operator → Option (Outcome State V)
  | .binary op => Compound.calculate op h old rhs
  | _ => some (.normal rhs,h)

inductive Branch where
  | skipped (v : V)
  | rejected
  deriving Repr, Lean.ToExpr

def Branch.out (h : World) : Branch → Outcome State V
  | .skipped v => (.normal v,h)
  | .rejected => (.typeError,h)

def Program.evaluate (p : Program) (h : World) : Option (Branch × World) := do
  let (.normal old,t) ← p.read h | none
  if p.op.skip old then return (.skipped old,t)
  let (.normal result,u) ← compute t old p.rhs p.op | none
  let (.normal false,w) ← set call u target p.key result obj u.nodes.length | none
  return (.rejected,w)

def Program.observe (p : Program) (h : World) (v : V) : Option World := do
  let (.normal actual,t) ← p.read h | none
  guard (decide (actual = v))
  return t

def verify (p : Program) (h : World) : Branch → Expect → Option World
  | .skipped old,.immediate expected => do
    guard (decide (old = expected))
    return h
  | .skipped _,.sideEffect v | .rejected,.throws (some v) => p.observe h v
  | .rejected,.throws none => some h
  | _,_ => none

def Program.run (p : Program) : Option World := do
  let h ← p.setup.prepare
  let (b,t) ← p.evaluate h
  verify p t b p.expected

def Program.check (p : Program) : Bool := p.run.isSome

inductive Reached (p : Program) (h : World) : Branch → World → Prop where
  | skipped : Get call h target p.key obj h.nodes.length (.normal old,t) →
      p.op.skip old = true → Reached p h (.skipped old) t
  | rejected : Get call h target p.key obj h.nodes.length (.normal old,t) →
      p.op.skip old = false → compute t old p.rhs p.op = some (.normal result,u) →
      Set call u target p.key result obj u.nodes.length (.normal false,w) →
      Reached p h .rejected w

variable {p : Program} {b : Branch} {h t : World}

theorem evaluate_iff : p.evaluate h = some (b,t) ↔ Reached p h b t := by
  rw [Program.evaluate]
  constructor
  · intro ok
    obtain ⟨⟨status,s⟩,get,next⟩ := unpack ok
    cases status with
    | typeError | throwValue => cases next
    | normal old =>
      change (if p.op.skip old then _ else _) = _ at next
      split at next
      next short => cases next; exact .skipped (get_iff.mpr get) short
      next no =>
        obtain ⟨⟨r,u⟩,op,more⟩ := unpack next
        cases r with
        | typeError | throwValue => cases more
        | normal result =>
          obtain ⟨⟨hit,w⟩,write,done⟩ := unpack more
          cases hit with
          | typeError | throwValue => cases done
          | normal yn =>
            cases yn <;> cases done
            exact .rejected (get_iff.mpr get) (Bool.eq_false_iff.mpr no) op (set_iff.mpr write)
  · intro proof
    cases proof with
    | skipped get short =>
      refine repack (get_iff.mp get) ?_
      dsimp only
      rw [short]; rfl
    | rejected get no op write =>
      refine repack (get_iff.mp get) ?_
      dsimp only
      rw [no]
      exact repack op (repack (set_iff.mp write) rfl)
end JsProof.Test262.CompoundWrite
