import Test262KeyedValidBlocks

/-!
Use certified source segments for long lists of independent blocks.
The declaration prefix and each block must end with a semicolon.
Two literal line feeds separate segments. No token crosses the cut.
The elaborator can propose the segmentation but the kernel checks
reassembly against every byte of the original script.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedValid
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
structure Parts where
  startText : String
  bodies : List String
  deriving Repr, Lean.ToExpr

def suffixes : List String → String
  | [] => ""
  | part::tail => "\n\n" ++ part ++ suffixes tail

def Parts.source (p : Parts) := p.startText ++ suffixes p.bodies

structure Program where
  inputs : List Declaration
  blocks : List Block
  deriving Repr, Lean.ToExpr

def readBlock (part : String) : Option Block := do Read.block (← Read.lex part)

def readBlocks : List String → Option (List Block)
  | [] => some []
  | part::tail => do return (← readBlock part)::(← readBlocks tail)

def parse (parts : Parts) : Option Program := do
  let ts ← Read.lex parts.startText
  let ds ← Read.entries ts.length ts
  let bs ← readBlocks parts.bodies
  return ⟨ds,bs⟩

def Program.check (p : Program) : Option Unit := do
  let g ← declarations [] p.inputs
  guard (decide (p.blocks.isEmpty = false))
  guard (p.blocks.all (Block.ok g))

def Program.both (p : Program) := p.check.isSome

inductive BlocksRead : List String → List Block → Prop
  | done : BlocksRead [] []
  | next : Read.lex s = some ts → Read.block ts = some b → BlocksRead ss bs →
      BlocksRead (s::ss) (b::bs)

def Parsed (parts : Parts) (p : Program) :=
  (∃ ts, Read.lex parts.startText = some ts ∧ Read.entries ts.length ts = some p.inputs) ∧
  BlocksRead parts.bodies p.blocks

def Correct (p : Program) :=
  ∃ g, (∀ choose, Bound choose [] p.inputs g) ∧ p.blocks.isEmpty = false ∧
    ∀ b, b ∈ p.blocks → b.Correct g

theorem blocks_read {ss : List String} {bs : List Block} (ok : readBlocks ss = some bs) :
    BlocksRead ss bs := by
  induction ss generalizing bs with
  | nil => cases ok;exact .done
  | cons s ss ih =>
    obtain ⟨_,first,more⟩ := unpack ok
    obtain ⟨_,lex,read⟩ := unpack first
    obtain ⟨_,rest,done⟩ := unpack more
    cases done
    exact .next lex read (ih rest)

theorem parsed {parts : Parts} {p : Program} (ok : parse parts = some p) : Parsed parts p := by
  obtain ⟨_,lex,more⟩ := unpack ok
  obtain ⟨_,ds,more⟩ := unpack more
  obtain ⟨_,bs,done⟩ := unpack more
  cases done
  exact ⟨⟨_,lex,ds⟩,blocks_read bs⟩

theorem all_blocks {g : Scope} {bs : List Block}
    (ok : bs.all (Block.ok g) = true) : ∀ b, b ∈ bs → b.Correct g := by
  induction bs with
  | nil => intro x no;cases no
  | cons b bs ih =>
    rw [List.all_cons] at ok
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    intro x yes
    cases yes with
    | head => exact Block.correct one
    | tail _ mem => exact ih rest x mem

theorem verified {p : Program} (ok : p.both = true) : Correct p := by
  have checked : p.check = some () := by
    cases found : p.check with
    | none => rw [Program.both,found] at ok;cases ok
    | some => rfl
  obtain ⟨g,init,more⟩ := unpack checked
  obtain ⟨_,ne,all⟩ := unpack more
  exact ⟨g,declared init,of_decide_eq_true (guarded ne),all_blocks (guarded all)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ header, ∃ parts : Parts, ∃ p, effective = script strict (header ++ parts.source) ∧
    headerOK header = true ∧ Parsed parts p ∧ Correct p

theorem passBoth {src header body : String} {parts : Parts} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (source : body = parts.source) (read : parse parts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨header,parts,p,congrArg (script mode) (bind.trans (congrArg (header ++ ·) source)),
    comment,parsed read,verified checked⟩
end JsProof.Test262.KeyedValid
