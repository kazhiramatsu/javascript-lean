import Test262RegExpTemplateSegments
import ObjectRegExpRangeInvalid

/-! Recover the complete token stream and arrow grammar from the
projected hints. Offsets, segment lengths, source text and terminal
boundaries are checked against the original lexers. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
namespace JsProof.Test262.RegExpTemplateSegments
open RegExpTemplateScan (initial continuation)
open RegExpArrowScan (permitted)
open RegExpNameParts (join Spells)
open Objects.Assign (bind_some_iff)


def words : List Segment → Words
  | [] => []
  | x::xs => x.words ++ words xs

def sources (ps : List Segment) := ps.map Segment.src

structure Seen (first : Bool) (n : Nat) (p : Segment) : Prop where
  pos : p.pos = n
  size : p.src.utf8ByteSize = p.width
  good : projected first p.pos p.width p.src = some p.words

inductive All : Bool → Nat → List Segment → Prop where
  | nil : All b n []
  | next : Seen b n p → All false (n + p.width) ps → All b n (p::ps)

theorem scanned (ok : All b n ps) :
    ∃ ts, read b n (sources ps) = some ts ∧ permitted ts = true ∧
      ts.map Lex.Token.kind = words ps := by
  induction ok with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | @next b n p ps h _ ih =>
    obtain ⟨ts,rest,allowed,text⟩ := ih
    obtain ⟨ys,accepted,checked⟩ := bind_some_iff.mp h.good
    obtain ⟨_,yes,given⟩ := bind_some_iff.mp checked
    obtain ⟨roles,legal⟩ := Bool.and_eq_true_iff.mp (Objects.RegExpRangeInvalid.guarded yes)
    have same := Option.some.inj given
    rw [h.pos] at accepted
    refine ⟨ys ++ ts,?_,append_permitted roles legal allowed,?_⟩
    · change read b n (p.src :: sources ps) = _
      rw [read,h.size,accepted]
      exact bind_some_iff.mpr ⟨_,rfl,bind_some_iff.mpr ⟨_,rest,rfl⟩⟩
    · rw [append_kinds,same,text,words]

def lex (ss : List String) (s : String) : Result Lex.Tokens :=
  if s = join ss then
    match read true 0 ss with
    | some ts => .ok ts
    | none => reject "syntax" "unrecognized regexp segment"
  else reject "syntax" "source and regexp segments disagree"

theorem tokens (binding : Spells (sources ps) body) (ok : All true 0 ps) :
    ∃ ts, lex (sources ps) body = .ok ts ∧ permitted ts = true ∧
      ts.map Lex.Token.kind = words ps := by
  obtain ⟨ts,hit,good,eq⟩ := scanned ok
  exact ⟨ts,by rw [lex,ite_eq_left binding.exact,hit],good,eq⟩

end JsProof.Test262.RegExpTemplateSegments
