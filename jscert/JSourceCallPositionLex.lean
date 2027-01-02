import JSourceCallReader

/-!
CallReader classifies the exact output of Flow.Reader.lex. The additional
display check verifies all byte spellings, both choices of quotation marks
for the directive and every gap. Coordinates always refer to the original
file, never to the generated, normalized module.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallPosition
open Typed CallTree CallReader
open Pipe (Package)

variable {source : String} {q child other : Code} {p : Package} {args : List Code}
  {i j a b : Nat} {k l : Token} {path alt : List Nat}

def spelling : Token → String
  | .self => "this"
  | .function => "function"
  | .x => "x"
  | .strict => "'use strict'"
  | .ret => "return"
  | .loop => "for"
  | .jump => "continue"
  | .yes => "true"
  | .no => "false"
  | .lp => "("
  | .rp => ")"
  | .lc => "{"
  | .rc => "}"
  | .comma => ","
  | .semi => ";"
  | .eq => "="

def width (k : Token) := (spelling k).utf8ByteSize

theorem width_pos (k : Token) : 0 < width k := by cases k <;> decide

def whitespace (c : Char) := c == ' ' || c == '\t' || c == '\n' || c == '\r'

abbrev Spells (s : String) (pos : Nat) (k : Token) : Prop :=
  let exact := ((bytes s).drop pos).take (width k)
  exact = bytes (spelling k) ∨ (k = .strict ∧ exact = bytes "\"use strict\"")

abbrev Raw := Flow.Reader.Tokens
abbrev RawToken := Flow.Reader.Token

abbrev Aligned (s : String) (cursor : Nat) (t : RawToken) (k : Token) : Prop :=
  cursor ≤ t.pos ∧ t.pos + width k ≤ s.utf8ByteSize ∧
  (((bytes s).drop cursor).take (t.pos - cursor)).all whitespace = true ∧ Spells s t.pos k

def checkBytes (s : String) : Nat → Raw → Tokens → Bool
  | cursor, [], [] => ((bytes s).drop cursor).all whitespace
  | cursor, t :: ts, k :: ks =>
    decide (Aligned s cursor t k) && checkBytes s (t.pos + width k) ts ks
  | _, _, _ => false

/-- The parser supplies all token kinds. The extra check never changes
acceptance or execution and is required only to expose physical locations. -/
structure Document where
  tree : Code
  stream : Raw

def written (q : Code) := emit (surface q)

def index (source : String) : Option Document := do
  let q ← CallReader.read source
  let .ok stream := Flow.Reader.lex source | none
  if checkBytes source 0 stream (written q) then some ⟨q,stream⟩ else none

structure Indexed (source : String) (doc : Document) : Prop where
  tree : Parsed source doc.tree
  lexed : Flow.Reader.lex source = .ok doc.stream
  checked : checkBytes source 0 doc.stream (written doc.tree) = true

variable {doc : Document}

theorem index_iff : index source = some doc ↔ Indexed source doc := by
  unfold index
  constructor
  · intro h
    obtain ⟨q,ok,hit⟩ := Option.bind_eq_some_iff.mp h
    cases lexed : Flow.Reader.lex source with
    | error _ => rw [lexed] at hit; cases hit
    | ok ts =>
      rw [lexed] at hit
      dsimp only at hit
      split at hit
      · cases hit; exact ⟨read_iff.mp ok,lexed,by assumption⟩
      · cases hit
  · intro h
    refine Option.bind_eq_some_iff.mpr ⟨doc.tree,read_iff.mpr h.tree,?_⟩
    rw [h.lexed]
    exact ite_eq_left h.checked

theorem Parsed.stream {s : String} (tree : Parsed s q) :
    ∃ ts, Flow.Reader.lex s = .ok ts ∧ project false ts = some (written q) :=
  (lex_iff.mp tree.tokens).2.2

theorem Indexed.projected (h : Indexed source doc) :
    project false doc.stream = some (written doc.tree) := by
  obtain ⟨_,lexed,seen⟩ := Parsed.stream h.tree
  rw [Except.ok.inj (h.lexed.symm.trans lexed)]
  exact seen

theorem Indexed.compiled (h : Indexed source doc) :
    CallReader.compile source = some (CallTree.expression doc.tree) :=
  CallReader.compile_iff.mpr ⟨_,h.tree,rfl⟩

theorem rejected (bad : CallReader.read source = none) : index source = none := by
  rw [index,bad]
  rfl

end JsProof.JSCert.Source.CallPosition

#print axioms JsProof.JSCert.Source.CallPosition.width_pos
#print axioms JsProof.JSCert.Source.CallPosition.index_iff
#print axioms JsProof.JSCert.Source.CallPosition.Parsed.stream
#print axioms JsProof.JSCert.Source.CallPosition.Indexed.projected
#print axioms JsProof.JSCert.Source.CallPosition.Indexed.compiled
#print axioms JsProof.JSCert.Source.CallPosition.rejected
