import Test262RegExpPassageRead

/-! A source binding split at complete literal operands.
Each part replays tokenization, the search and the carried offset.
The same Pass predicate applies to an unpartitioned source. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpPassage
open Objects.RegExpPassage (Marker join advance endAt Flow)
open RegExpNameParts (Spells)

structure Piece where
  raw : String
  words : List Values.Text
  next : Marker
  deriving Lean.ToExpr

structure Proposal where
  introText : String
  name : String
  parts : List Piece
  ending : String
  tail : Lex.Tokens
  plan : Script
  spans : List String
  deriving Lean.ToExpr

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a ss b ts p, LexedWith (lex a ss b) strict effective ts ∧
    parse ts = some p ∧ Verified p

structure Link (a : Script) (r : Marker) (part : Piece) (ps : List Piece) : Prop where
  read : decode ps.isEmpty part.raw = some part.words
  scan : advance a.pattern r (join part.words) (join (blocks (ps.map Piece.words))) = some part.next

inductive Chain (a : Script) : Marker → List Piece → Marker → Prop
  | stop : endAt a.pattern t = true → Chain a t [] t
  | next : Link a r b bs → Chain a b.next bs t → Chain a r (b::bs) t

theorem chain (steps : Chain a r ps t) :
    read (ps.map Piece.raw) = some (ps.map Piece.words) ∧
    Flow a.pattern r (blocks (ps.map Piece.words)) t := by
  induction steps with
  | stop ok => exact ⟨rfl,.endAt ok⟩
  | @next r b bs t link _ ih =>
    refine ⟨?_,.next link.scan ih.2⟩
    rw [List.map_cons,read,List.isEmpty_map,link.read,ih.1]
    rfl

theorem pass_parts {src header body first last name : String} {strict : Bool}
    {a : Script} {ps : List Piece} {t : Marker} {tokens : Lex.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (spelled : Spells (first :: ps.map Piece.raw ++ [last]) body)
    (intro : introName first = some name)
    (lexed : RegExpScan.continuation 0 last.utf8ByteSize last = some tokens)
    (parsed : suffix name (tokens.map Lex.Token.kind) = some a)
    (nonempty : (terms (ps.map Piece.words)).isEmpty = false)
    (init : enabled a = true) (steps : Chain a {} ps t) (compare : t.hits = a.target) :
    Pass strict (script strict src) := by
  obtain ⟨decoded,flow⟩ := chain steps
  let ts : Input := ⟨name,ps.map Piece.words,tokens⟩
  have scan : lex first (ps.map Piece.raw) last body = .ok ts := by
    rw [lex,ite_eq_left spelled.exact,tokenize,intro,decoded,lexed]
    rfl
  refine ⟨first,ps.map Piece.raw,last,ts,⟨a,ts.words⟩,lexedWith _ bind comment scan strict,
    ?_,complete init nonempty flow compare⟩
  unfold parse ts
  dsimp only
  rw [nonempty,parsed];rfl

end JsProof.Test262.RegExpPassage
