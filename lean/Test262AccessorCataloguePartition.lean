import Test262AccessorCatalogueRead

/-!
The checker consumes all tokens and executes every condition. A partition of its work is allowed only with a proof about the identical unpartitioned lexer and parser.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AccessorCatalogue
open Values (Text Number)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key Heap)
open IntrinsicType (Path Callability typeOf)

namespace Read

/-- A checkpoint can stop at a statement boundary. Its suffix remains
arbitrary, so no acceptance depends on a temporary end of input. -/
def consume : Nat → Tokens → Option (Program × Tokens)
  | 0,ts => some ([],ts)
  | n+1,ts => do
    let (q,us) ← statement ts
    let (qs,more) ← consume n us
    pure (q::qs,more)

def Prefix (ts : Tokens) (p : Program) : Prop :=
  (fun tail => consume p.length (ts ++ tail)) =
    (fun tail => some (p,tail))

variable {ts us more : Tokens} {p r : Program}

theorem consecutive (a : consume p.length ts = some (p,us))
    (b : consume r.length us = some (r,more)) :
    consume (p ++ r).length ts = some (p ++ r,more) := by
  induction p generalizing ts with
  | nil => cases a; exact b
  | cons q qs ih =>
    obtain ⟨⟨_,middle⟩,head,a⟩ := unpack a
    obtain ⟨⟨_,_⟩,tail,a⟩ := unpack a
    cases a
    exact repack head (repack (ih tail) rfl)

theorem Prefix.prepend (a : Prefix ts p) (b : consume r.length us = some (r,[])) :
    consume (p ++ r).length (ts ++ us) = some (p ++ r,[]) :=
  consecutive (congrFun a us) b

theorem complete {n : Nat} (clean : consume p.length ts = some (p,[]))
    (fits : p.length ≤ n) : block n ts = some p := by
  induction p generalizing n ts with
  | nil => cases clean; cases n <;> rfl
  | cons q qs ih =>
    cases n with
    | zero => cases fits
    | succ n =>
      obtain ⟨⟨_,middle⟩,head,clean⟩ := unpack clean
      obtain ⟨⟨_,_⟩,tail,clean⟩ := unpack clean
      cases clean
      cases ts with
      | nil => cases head
      | cons u us => exact repack head (repack (ih tail (Nat.le_of_succ_le_succ fits)) rfl)

theorem exactLength {n : Nat} (ok : block n ts = some p) :
    consume p.length ts = some (p,[]) ∧ p.length ≤ n := by
  induction n generalizing p ts with
  | zero =>
    cases ts with
    | nil => cases ok; exact ⟨rfl,.refl⟩
    | cons => cases ok
  | succ n ih =>
    cases ts with
    | nil => cases ok; exact ⟨rfl,Nat.zero_le _⟩
    | cons u us =>
      obtain ⟨⟨q,more⟩,head,ok⟩ := unpack ok
      obtain ⟨qs,tail,ok⟩ := unpack ok
      cases ok
      obtain ⟨scan,size⟩ := ih tail
      exact ⟨repack head (repack scan rfl),Nat.succ_le_succ size⟩

end Read

structure Part where
  chunk : FunctionAlias.Chunk.Piece
  tests : Program
  deriving Lean.ToExpr

structure Verified (line : Bool) (text : String) (ts : Tokens) (p : Program) : Prop where
  chars : FunctionAlias.Chunk.Scanned line text ts
  read : Read.consume p.length ts = some (p,[])
  holds : Passed realm 0 callable p

theorem Part.join {x : Part} {line : Bool} {text : String} {ts : Tokens} {p : Program}
    (chars : x.chunk.Verified line)
    (read : Read.Prefix x.chunk.tokens x.tests)
    (valid : valid realm 0 callable x.tests = true)
    (tail : Verified x.chunk.next text ts p) :
    Verified line (x.chunk.before text) (x.chunk.tokens ++ ts) (x.tests ++ p) :=
  ⟨FunctionAlias.Chunk.Piece.join chars tail.chars,read.prepend tail.read,
    (valid_iff.mp valid).append tail.holds⟩

theorem Part.last {x : Part} {line : Bool}
    (chars : x.chunk.Finished line)
    (read : Read.consume x.tests.length x.chunk.tokens = some (x.tests,[]))
    (valid : valid realm 0 callable x.tests = true) :
    Verified line x.chunk.text x.chunk.tokens x.tests :=
  ⟨FunctionAlias.Chunk.Piece.endOfInput chars,read,valid_iff.mp valid⟩

theorem whole {text : String} {ts : Tokens} {p : Program}
    (proof : Verified false text ts p) (fits : p.length ≤ 96) :
    lex text = .ok ts ∧ parse ts = some p ∧ Passed realm 0 callable p :=
  ⟨FunctionAlias.Chunk.lexical proof.chars,Read.complete proof.read fits,proof.holds⟩

end JsProof.Test262.AccessorCatalogue
